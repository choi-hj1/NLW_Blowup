module

public import NLW.Scalar.JoinError
public import NLW.Scalar.JoinWeakFamily
public import NLW.Scalar.FieldWeight
public import NLW.Scalar.TemporalMovingCell

import NLW.Scalar.JoinTruncationTerms
import NLW.Scalar.JoinedErrorWeights
import NLW.Scalar.BackwardSmoothWeight
import Mathlib.Analysis.Calculus.ParametricIntegral
import NLW.Scalar.JoinedSchedule
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regular bounds for the low joining operator

The localized input of Lemma 9.6 and its time velocity are multiplied by the actual joining symbol.
The bounds retain the input threshold before the final physical cutoff in the proof of Theorem 6.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "L2Space" => Lp ℂ 2 (volume : Measure Space)

variable {h δ : ℝ}

local notation "H[" h ", " δ "]" => sourceScheduleScale h δ
local notation "L[" h ", " δ "]" => (fun a : ℝ ↦ Real.log (H[h, δ] a)⁻¹)
local notation "lam" => japaneseBracket
local notation "D[" h ", " δ "]" =>
  (fun z : ST ↦ d4 (H[h, δ] (Prod.fst z)) (lam (Prod.snd z)))
local notation "M[" h ", " δ "]" =>
  (fun z : ST ↦ sourceTemporalMultiplier h δ (Prod.fst z) (lam (Prod.snd z)))
local notation "p[" h ", " δ "]" => (fun z : ST ↦ (joinSymbol h δ z : ℂ))
local notation "pDt[" h ", " δ "]" => (fun z : ST ↦ (joinSymbolDt h δ z : ℂ))
local notation "e[" ρ ", " h ", " δ "]" =>
  (fun z : ST ↦ joinError ρ h δ (Prod.fst z) (Prod.snd z))
local notation "eDt[" ρ ", " h ", " δ "]" =>
  (fun z : ST ↦ deriv (fun a ↦ joinError ρ h δ a (Prod.snd z)) (Prod.fst z))

private theorem join_low_scale_lt_one (hh : 0 < h) {a : ℝ} (ha : 0 < L[h, δ] a) :
    H[h, δ] a < 1 := by
  have hH : 0 < H[h, δ] a := mul_pos hh (Real.exp_pos _)
  exact (one_lt_inv₀ hH).mp
    ((Real.log_pos_iff (inv_nonneg.mpr hH.le)).mp ha)

private theorem join_low_d4_le_two {a : ℝ} (hh : 0 < h) {ξ : Space}
    (hξ : lam ξ ≤ (H[h, δ] a ^ 5)⁻¹) : d4 (H[h, δ] a) (lam ξ) ≤ 2 := by
  have hH : 0 < H[h, δ] a ^ 5 := pow_pos (mul_pos hh (Real.exp_pos _)) _
  have hprod : H[h, δ] a ^ 5 * lam ξ ≤ 1 := by
    calc
      _ ≤ H[h, δ] a ^ 5 * (H[h, δ] a ^ 5)⁻¹ := mul_le_mul_of_nonneg_left hξ hH.le
      _ = 1 := mul_inv_cancel₀ hH.ne'
  rw [d4, show (2 : ℝ) = 1 + 1 by norm_num]
  exact add_le_add le_rfl
    (pow_le_one₀ (mul_nonneg hH.le (japaneseBracket_pos ξ).le) hprod)

private theorem join_low_d4_le_two_mul_pow (hh : 0 < h) {z : ST}
    (hH : H[h, δ] z.1 ≤ 1) : D[h, δ] z ≤ 2 * lam z.2 ^ 4 := by
  have h₀ : 0 ≤ H[h, δ] z.1 := (mul_pos hh (Real.exp_pos _)).le
  have hmul : H[h, δ] z.1 ^ 5 * lam z.2 ≤ lam z.2 :=
    mul_le_of_le_one_left (japaneseBracket_pos z.2).le (pow_le_one₀ h₀ hH)
  change d4 (H[h, δ] z.1) (lam z.2) ≤ _
  rw [d4, two_mul]
  exact add_le_add (one_le_pow₀ (one_le_japaneseBracket z.2))
    (pow_le_pow_left₀ (mul_nonneg (pow_nonneg h₀ _) (japaneseBracket_pos z.2).le) hmul 4)

private theorem join_low_d4_nonneg (z : ST) : 0 ≤ D[h, δ] z := by
  unfold d4
  positivity

private theorem join_low_error_product_le (hh : 0 < h) {z : ST} (hH : H[h, δ] z.1 ≤ 1)
    {v : ℂ} {C : ℝ} {R : ℕ}
    (hv : ‖v‖ ≤ C * H[h, δ] z.1 ^ R * (lam z.2 ^ (4 : ℕ))⁻¹) :
    D[h, δ] z * ‖v‖ ≤ 2 * C * H[h, δ] z.1 ^ R := by
  calc
    _ ≤ (2 * lam z.2 ^ 4) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (join_low_d4_le_two_mul_pow hh hH) (norm_nonneg _)
    _ ≤ (2 * lam z.2 ^ 4) * (C * H[h, δ] z.1 ^ R * (lam z.2 ^ (4 : ℕ))⁻¹) :=
      mul_le_mul_of_nonneg_left hv (by positivity)
    _ = _ := by
      rw [show (2 * lam z.2 ^ 4) * (C * H[h, δ] z.1 ^ R * (lam z.2 ^ (4 : ℕ))⁻¹) =
        (2 * C * H[h, δ] z.1 ^ R) * (lam z.2 ^ 4 * (lam z.2 ^ (4 : ℕ))⁻¹) from by ring,
        mul_inv_cancel₀ (pow_ne_zero _ (japaneseBracket_pos z.2).ne'), mul_one]

/-- The four contributions to the localized joining multiplier have bounded
fourth-order weight. The differentiated cutoff retains its inverse logarithm,
and the two Taylor errors retain any prescribed power of the scale. -/
theorem exists_join_low_field_symbol_bounds (ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1) (δ : ℝ) (R : ℕ) :
    ∃ Cₚ C₀ C₁ : ℝ, 0 ≤ Cₚ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      ∀ {h : ℝ}, 0 < h → ∀ z : ST, 1 < L[h, δ] z.1 →
        D[h, δ] z * ‖p[h, δ] z‖ ≤ 2 ∧
        D[h, δ] z * ‖pDt[h, δ] z‖ ≤ Cₚ / L[h, δ] z.1 ∧
        D[h, δ] z * ‖e[ρ, h, δ] z‖ ≤ C₀ * H[h, δ] z.1 ^ R ∧
        D[h, δ] z * ‖eDt[ρ, h, δ] z‖ ≤ C₁ * H[h, δ] z.1 ^ R := by
  obtain ⟨Cp, hCp, hp⟩ := exists_joinSymbol_time_derivative_bounds δ
  obtain ⟨C₀, hC₀, he₀⟩ := exists_iteratedDeriv_joinError_le ρ hρ δ 0 4 R
  obtain ⟨C₁, hC₁, he₁⟩ := exists_iteratedDeriv_joinError_le ρ hρ δ 1 4 R
  refine ⟨2 * Cp, 2 * C₀, 2 * C₁, by positivity, by positivity, by positivity, ?_⟩
  intro h hh z hz
  have hL := zero_lt_one.trans hz
  refine ⟨?_, ?_,
    join_low_error_product_le hh (join_low_scale_lt_one hh hL).le
      (by simpa only [iteratedDeriv_zero] using he₀ h z.1 hh hz z.2),
    join_low_error_product_le hh (join_low_scale_lt_one hh hL).le
      (by simpa only [iteratedDeriv_one] using he₁ h z.1 hh hz z.2)⟩
  · rw [Complex.norm_real]
    by_cases hξ : lam z.2 ≤ (H[h, δ] z.1 ^ 5)⁻¹
    · have hb := joinSymbol_mem_Icc (h := h) (δ := δ) z
      rw [Real.norm_of_nonneg hb.1]
      exact (mul_le_of_le_one_right (join_low_d4_nonneg z) hb.2).trans
        (join_low_d4_le_two hh hξ)
    · rw [joinSymbol_eq_zero hh hL (le_of_lt (lt_of_not_ge hξ)), norm_zero, mul_zero]
      norm_num
  · rw [Complex.norm_real]
    by_cases hξ : lam z.2 ≤ (H[h, δ] z.1 ^ 5)⁻¹
    · rw [mul_div_assoc]
      exact mul_le_mul (join_low_d4_le_two hh hξ) (hp h hh z hz.le).1
        (norm_nonneg _) (by norm_num)
    · rw [(joinSymbol_time_derivatives_eq_zero hh hL
        (Or.inr (lt_of_not_ge hξ))).1, norm_zero, mul_zero]
      positivity

/-- The actual multiplier of the spatially localized joining operator, in
the convention used by the complementary multiplier in `JoinBackwardInputs`. -/
@[expose] noncomputable def joinLowSymbol (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (z : ST) : ℂ :=
  (joinSymbol h δ z : ℂ) + joinError ρ h δ z.1 z.2

/-- The first multiplier jet, obtained by differentiating the cutoff and its
Taylor error with respect to time. -/
@[expose] noncomputable def joinLowSymbolDt (ρ : 𝓢(Space, ℂ)) (h δ : ℝ) (z : ST) : ℂ :=
  (joinSymbolDt h δ z : ℂ) + deriv (fun a ↦ joinError ρ h δ a z.2) z.1

/-- The localized multiplier is the convolution of the Fourier cutoff with
the original joining symbol. -/
theorem joinLowSymbol_eq_complexConvolution (ρ : 𝓢(Space, ℂ)) (z : ST) :
    joinLowSymbol ρ h δ z =
      complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ)))
        (fun ξ : Space ↦ (joinSymbol h δ (z.1, ξ) : ℂ)) z.2 := by
  rw [joinLowSymbol, joinError, add_sub_cancel]

/-- On the logarithmic tail, the frequency convolution of the first symbol
jet is the sum of the cutoff derivative and the Taylor-error derivative. -/
theorem joinLowSymbolDt_eq_complexConvolution (ρ : 𝓢(Space, ℂ))
    (hh : 0 < h) (z : ST) (hz : 1 < L[h, δ] z.1) :
    joinLowSymbolDt ρ h δ z =
      complexConvolution (↑(𝓕 ρ : 𝓢(Space, ℂ)))
        (fun ξ : Space ↦ (joinSymbolDt h δ (z.1, ξ) : ℂ)) z.2 := by
  have he := iteratedDeriv_joinError_eq ρ hh 1 hz z.2
  simp only [iteratedDeriv_one] at he
  rw [joinLowSymbolDt, he]
  exact add_sub_cancel ..

/-- The actual multiplier is the spatial Fourier transform of the physically
truncated kernel on the logarithmic tail. -/
theorem joinLowSymbol_eq_fourier_joinPhysicalKernelFamily (ρ : 𝓢(Space, ℂ))
    (hh : 0 < h) (z : ST) (hz : 1 < L[h, δ] z.1) :
    joinLowSymbol ρ h δ z = 𝓕 (fun x ↦ joinPhysicalKernelFamily ρ h δ (z.1, x)) z.2 := by
  have ha : 0 < L[h, δ] z.1 := zero_lt_one.trans hz
  have hH : 0 < H[h, δ] z.1 ∧ H[h, δ] z.1 < 1 :=
    ⟨mul_pos hh (Real.exp_pos _), join_low_scale_lt_one hh ha⟩
  let P := joinSymbolSchwartz h δ z.1 hh ha
  have hK : (fun x ↦ joinPhysicalKernelFamily ρ h δ (z.1, x)) =
      (joinPhysicalKernel ρ P : Space → ℂ) :=
    funext (joinPhysicalKernelFamily_eq_joinPhysicalKernel ρ hh hH)
  rw [hK, ← SchwartzMap.fourier_coe, fourier_joinPhysicalKernel,
    joinLowSymbol_eq_complexConvolution, complexConvolution_eq]
  rw [← show (P : Space → ℂ) = fun ξ ↦ (joinSymbol h δ (z.1, ξ) : ℂ) from
    funext (joinSymbolSchwartz_apply h δ z.1 hh ha)]
  exact (SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) P z.2).symm

/-- The existing spatial `L²` convolution acts by the actual low joining
multiplier on each late slice. -/
theorem ae_fourier_joinLowMultiplierL2 (ρ : 𝓢(Space, ℂ)) (hh : 0 < h)
    {a : ℝ} (ha : 1 < L[h, δ] a) (w : L2Space) :
    (𝓕 (joinMultiplierL2 ρ (joinSymbolSchwartz h δ a hh (zero_lt_one.trans ha)) w) :
        L2Space) =ᵐ[volume]
      fun ξ ↦ joinLowSymbol ρ h δ (a, ξ) * (𝓕 w : L2Space) ξ := by
  filter_upwards [ae_fourier_joinMultiplierL2 ρ
    (joinSymbolSchwartz h δ a hh (zero_lt_one.trans ha)) w] with ξ hξ
  rw [hξ, joinLowSymbol_eq_complexConvolution, ← SchwartzMap.fourier_coe]
  rw [show (joinSymbolSchwartz h δ a hh (zero_lt_one.trans ha) : Space → ℂ) =
    fun y ↦ (joinSymbol h δ (a, y) : ℂ) from
      funext (joinSymbolSchwartz_apply h δ a hh (zero_lt_one.trans ha))]

/-- The two Fourier symbols in the weak time Leibniz rule are precisely the
localized multiplier and its first jet on the temporal cutoff plateau. -/
theorem fourier_localizedJoinKernel_first_jet (ρ : 𝓢(Space, ℂ))
    (hρ : HasCompactSupport (ρ : Space → ℂ)) (hh : 0 < h)
    {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hs : tsupport c ⊆ joinAdmissibleTimes h δ)
    {a : ℝ} (ha : 1 < L[h, δ] a) (hone : ∀ᶠ b in 𝓝 a, c b = 1) (ξ : Space) :
    let k := localizedJoinKernel ρ hρ hh hc hs
    𝓕 (fun x ↦ k.toFun (a, x)) ξ = joinLowSymbol ρ h δ (a, ξ) ∧
      𝓕 (fun x ↦ k.dt.toFun (a, x)) ξ = joinLowSymbolDt ρ h δ (a, ξ) := by
  intro k
  have hA : a ∈ joinAdmissibleTimes h δ :=
    ⟨mul_pos hh (Real.exp_pos _), join_low_scale_lt_one hh (zero_lt_one.trans ha)⟩
  have hj := localizedJoinKernel_time_jets ρ hρ hh hc hs hA hone
  constructor
  · rw [show (fun x ↦ k.toFun (a, x)) = fun x ↦ joinPhysicalKernelFamily ρ h δ (a, x) from
      funext (fun x ↦ (hj x).1)]
    exact (joinLowSymbol_eq_fourier_joinPhysicalKernelFamily ρ hh (a, ξ) ha).symm
  · obtain ⟨r, hr⟩ := exists_closedBall_tsupport_joinSymbol_jets hh
      (T := {a}) isCompact_singleton (singleton_subset_iff.mpr hA)
    have hcompactReal : HasCompactSupport (fun x : Space ↦ joinSymbolDt h δ (a, x)) :=
      (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure
        (hr a (mem_singleton a)).2.1
    have hcompact : HasCompactSupport (fun x : Space ↦ (joinSymbolDt h δ (a, x) : ℂ)) :=
      hcompactReal.comp_left Complex.ofReal_zero
    have hsmooth : ContDiff ℝ ∞ (fun x : Space ↦ joinSymbolDt h δ (a, x)) := by
      rw [← contDiffOn_univ]
      exact (contDiffOn_joinSymbolDt_admissible hh).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ ↦ ⟨hA, mem_univ x⟩)
    let P := hcompact.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsmooth)
    have hP : (P : Space → ℂ) = fun x ↦ (joinSymbolDt h δ (a, x) : ℂ) := rfl
    have hk : (fun x ↦ k.dt.toFun (a, x)) = (joinPhysicalKernel ρ P : Space → ℂ) := by
      funext x
      rw [(hj x).2.1, joinPhysicalKernel_apply, hP]
    rw [hk, ← SchwartzMap.fourier_coe, fourier_joinPhysicalKernel,
      joinLowSymbolDt_eq_complexConvolution ρ hh (a, ξ) ha, complexConvolution_eq, ← hP]
    exact SchwartzMap.convolution_apply (ContinuousLinearMap.mul ℂ ℂ) (𝓕 ρ) P ξ

/-- The first jet is the time derivative of the actual localized multiplier.
Differentiation through the frequency convolution uses the uniform bound on
the first cutoff derivative on the logarithmic tail. -/
theorem hasDerivAt_joinLowSymbol (ρ : 𝓢(Space, ℂ)) (hh : 0 < h)
    {a : ℝ} (ha : 1 < L[h, δ] a) (ξ : Space) :
    HasDerivAt (fun b ↦ joinLowSymbol ρ h δ (b, ξ)) (joinLowSymbolDt ρ h δ (a, ξ)) a := by
  let I : Set ℝ := {b | 1 < L[h, δ] b}
  let K : 𝓢(Space, ℂ) := 𝓕 ρ
  have hI : IsOpen I := isOpen_lt continuous_const (contDiff_log_inv_sourceScheduleScale hh).continuous
  have hnear : ∀ᶠ b in 𝓝 a, b ∈ I := hI.mem_nhds ha
  have hH (b : ℝ) (hb : b ∈ I) : 0 < H[h, δ] b ∧ H[h, δ] b < 1 :=
    ⟨mul_pos hh (Real.exp_pos _), join_low_scale_lt_one hh (zero_lt_one.trans hb)⟩
  have hp (b : ℝ) : AEStronglyMeasurable (fun y ↦ K y * p[h, δ] (b, ξ - y)) volume :=
    K.continuous.aestronglyMeasurable.mul
      ((Complex.continuous_ofReal.measurable.comp (measurable_joinSymbol h δ)).comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hpDt : AEStronglyMeasurable (fun y ↦ K y * pDt[h, δ] (a, ξ - y)) volume := by
    apply K.continuous.aestronglyMeasurable.mul
    apply Continuous.aestronglyMeasurable
    apply Complex.continuous_ofReal.comp
    rw [← continuousOn_univ]
    exact (contDiffOn_joinSymbolDt_admissible hh).continuousOn.comp
      (continuous_const.prodMk (continuous_const.sub continuous_id)).continuousOn
      (fun y _ ↦ ⟨hH a ha, mem_univ (ξ - y)⟩)
  have hd (b : ℝ) (hb : b ∈ I) (y : Space) :
      HasDerivAt (fun t ↦ p[h, δ] (t, y)) (pDt[h, δ] (b, y)) b := by
    have hslice : ContDiffOn ℝ ∞ (fun t ↦ joinSymbol h δ (t, y)) I :=
      (contDiffOn_joinSymbol hh).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun t ht ↦ (hH t ht).2)
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt b
      ((hslice.contDiffAt (hI.mem_nhds hb)).differentiableAt (by simp)).hasDerivAt
  have hKi : Integrable (fun y : Space ↦ K y) volume := K.integrable
  have hint : Integrable (fun y ↦ K y * p[h, δ] (a, ξ - y)) := by
    refine hKi.norm.mono' (hp a) (Eventually.of_forall fun y ↦ ?_)
    have hb := joinSymbol_mem_Icc (h := h) (δ := δ) (a, ξ - y)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hb.2
  obtain ⟨B, hB, hBnd⟩ := exists_joinSymbol_time_derivative_bounds δ
  have hdom : ∀ y b, b ∈ I → ‖K y * pDt[h, δ] (b, ξ - y)‖ ≤ ‖K y‖ * B := by
    intro y b hb
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left ((hBnd h hh (b, ξ - y) hb.le).1.trans
      (div_le_self hB hb.le)) (norm_nonneg _)
  have hconv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hI.mem_nhds ha)
    (hnear.mono fun b _ ↦ hp b) hint hpDt (Eventually.of_forall hdom)
    (hKi.norm.mul_const B)
    (Eventually.of_forall fun y b hb ↦ (hd b hb (ξ - y)).const_mul (K y))).2
  simp_rw [joinLowSymbol_eq_complexConvolution]
  rw [joinLowSymbolDt_eq_complexConvolution ρ hh (a, ξ) ha]
  exact hconv

/-- On differentiable Fourier slices, the regular velocity profile uses the
actual time derivative of the joined field. -/
theorem hasDerivAt_joinLowField (ρ : 𝓢(Space, ℂ)) (hh : 0 < h)
    {a : ℝ} (ha : 1 < L[h, δ] a) {ξ : Space} {w : ℝ → ℂ} {v : ℂ}
    (hw : HasDerivAt w v a) :
    HasDerivAt (fun b ↦ joinLowSymbol ρ h δ (b, ξ) * w b)
      (joinLowSymbol ρ h δ (a, ξ) * v + joinLowSymbolDt ρ h δ (a, ξ) * w a) a := by
  change HasDerivAt ((fun b ↦ joinLowSymbol ρ h δ (b, ξ)) * w) _ a
  simpa only [add_comm] using (hasDerivAt_joinLowSymbol ρ hh ha ξ).mul hw

private theorem join_low_memLp_of_bounded_mul {ν : Measure ST}
    {u : ST → ℂ} {m : ST → ℂ} {c : ℝ}
    (hu : MemLp u 2 ν) (hm : AEStronglyMeasurable m ν) (hc : 0 ≤ c)
    (hb : ∀ᵐ z ∂ν, ‖m z‖ ≤ c) :
    MemLp (fun z ↦ m z * u z) 2 ν ∧
      lpNorm (fun z ↦ m z * u z) 2 ν ≤ c * lpNorm u 2 ν := by
  have hmu := hm.mul hu.aestronglyMeasurable
  have hmajor := hu.const_smul c
  have hle : ∀ᵐ z ∂ν, ‖m z * u z‖ ≤ ‖(c • u) z‖ := by
    filter_upwards [hb] with z hz
    rw [norm_mul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  refine ⟨hmajor.of_le hmu hle, ?_⟩
  calc
    _ ≤ lpNorm (c • u) 2 ν := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hmu hle)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

private theorem join_low_measurable_scale : Measurable H[h, δ] :=
  (show Continuous H[h, δ] by unfold sourceScheduleScale; fun_prop).measurable

private theorem join_low_measurable_bracket : Measurable (fun z : ST ↦ lam z.2) :=
  lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd

private theorem join_low_measurable_symbolDt {ν : Measure ST} (hh : 0 < h)
    (hL : ∀ᵐ z ∂ν, 1 < L[h, δ] z.1) : AEStronglyMeasurable pDt[h, δ] ν := by
  have hl : Measurable (fun z : ST ↦ L[h, δ] z.1) :=
    Real.measurable_log.comp (join_low_measurable_scale.comp measurable_fst).inv
  have hu := Real.measurable_log.comp join_low_measurable_bracket
  have hq := (hu.div hl).sub_const (4 : ℝ)
  have hv := (hu.mul_const δ).neg.div (hl.pow_const (2 : ℕ))
  apply (Complex.continuous_ofReal.measurable.comp
    (((measurable_deriv joinCutoff).comp hq).mul hv)).aestronglyMeasurable.congr
  filter_upwards [hL] with z hz
  rw [joinSymbolDt_eq hh (zero_lt_one.trans hz).ne']
  rfl

/-- The localized field and its product-rule velocity have the two regular Fourier bounds at
threshold `2 * Cb`, using the two input profiles of (9.27) for the already spatially localized
field. The constant is uniform in the activation schedule, the scale prefactor, and the starting
time in the logarithmic tail. -/
theorem exists_join_low_field_regular_bound (ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1) (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {h : ℝ}, 0 < h → ∀ {ν : Measure ST}, (∀ᵐ z ∂ν, 1 < L[h, δ] z.1) →
      ∀ {A : ℕ → ℝ} (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (t K : ℕ → ℝ) (γ Cb : ℝ) (w wDt : ST → ℂ),
        let W := sourceTemporalWeightedProfile hB t K γ h δ (2 * Cb)
        MemLp (W 0 w) 2 ν → MemLp (W 1 wDt) 2 ν →
        let q := fun z ↦ joinLowSymbol ρ h δ z * w z
        let qDt := fun z ↦ joinLowSymbol ρ h δ z * wDt z + joinLowSymbolDt ρ h δ z * w z
        let Q := fun z ↦ D[h, δ] z • W 0 q z
        let QDt := fun z ↦ D[h, δ] z • W 1 qDt z
        MemLp Q 2 ν ∧ MemLp QDt 2 ν ∧
          lpNorm Q 2 ν + lpNorm QDt 2 ν ≤
            C * (lpNorm (W 0 w) 2 ν + lpNorm (W 1 wDt) 2 ν) := by
  obtain ⟨Cp, C₀, C₁, hCp, hC₀, hC₁, hb⟩ := exists_join_low_field_symbol_bounds ρ hρ δ 0
  refine ⟨2 + C₀ + (Cp + C₁), by positivity, ?_⟩
  intro h hh ν hL A hB t K γ Cb w wDt W hw hwDt q qDt Q QDt
  have hH : Measurable (fun z : ST ↦ H[h, δ] z.1) :=
    join_low_measurable_scale.comp measurable_fst
  have hD : Measurable D[h, δ] :=
    measurable_const.add (((hH.pow_const 5).mul join_low_measurable_bracket).pow_const 4)
  have hM : Measurable M[h, δ] :=
    join_low_measurable_bracket.add (join_low_measurable_scale.comp measurable_fst).inv
  have hweight : ∀ z : ST, 0 ≤ (M[h, δ] z)⁻¹ ∧ (M[h, δ] z)⁻¹ ≤ 1 := by
    intro z
    have hH : 0 < H[h, δ] z.1 := mul_pos hh (Real.exp_pos _)
    have hm : 1 ≤ M[h, δ] z :=
      (one_le_japaneseBracket z.2).trans (le_add_of_nonneg_right (inv_nonneg.mpr hH.le))
    exact ⟨inv_nonneg.mpr (zero_le_one.trans hm), inv_le_one_of_one_le₀ hm⟩
  let m := fun z : ST ↦ D[h, δ] z • joinLowSymbol ρ h δ z
  let mDt := fun z : ST ↦ (D[h, δ] z * (M[h, δ] z)⁻¹) • joinLowSymbolDt ρ h δ z
  have hmp : Measurable p[h, δ] := Complex.continuous_ofReal.measurable.comp (measurable_joinSymbol h δ)
  have hm : AEStronglyMeasurable m ν :=
    hD.aestronglyMeasurable.smul
      (hmp.add (measurable_joinError ρ h δ)).aestronglyMeasurable
  have hmeDt : AEStronglyMeasurable eDt[ρ, h, δ] ν := by
    simpa only [iteratedDeriv_one] using aestronglyMeasurable_iteratedDeriv_joinError ρ hh hL 1
  have hmDt : AEStronglyMeasurable mDt ν :=
    (hD.mul hM.inv).aestronglyMeasurable.smul
      ((join_low_measurable_symbolDt hh hL).add hmeDt)
  have hbm : ∀ᵐ z ∂ν, ‖m z‖ ≤ 2 + C₀ := by
    filter_upwards [hL] with z hz
    obtain ⟨hp, _, he, _⟩ := hb hh z hz
    rw [pow_zero, mul_one] at he
    dsimp only [m]
    rw [joinLowSymbol, norm_smul, Real.norm_of_nonneg (join_low_d4_nonneg z)]
    calc
      _ ≤ D[h, δ] z * (‖p[h, δ] z‖ + ‖e[ρ, h, δ] z‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le ..) (join_low_d4_nonneg z)
      _ ≤ _ := by rw [mul_add]; exact add_le_add hp he
  have hbmDt : ∀ᵐ z ∂ν, ‖mDt z‖ ≤ Cp + C₁ := by
    filter_upwards [hL] with z hz
    obtain ⟨_, hp, _, he⟩ := hb hh z hz
    rw [pow_zero, mul_one] at he
    dsimp only [mDt]
    rw [joinLowSymbolDt, norm_smul,
      Real.norm_of_nonneg (mul_nonneg (join_low_d4_nonneg z) (hweight z).1)]
    calc
      _ ≤ D[h, δ] z * (‖pDt[h, δ] z‖ + ‖eDt[ρ, h, δ] z‖) :=
        mul_le_mul (mul_le_of_le_one_right (join_low_d4_nonneg z) (hweight z).2)
          (norm_add_le ..) (norm_nonneg _) (join_low_d4_nonneg z)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (hp.trans (div_le_self hCp hz.le)) he
  obtain ⟨hQ, hQn⟩ := join_low_memLp_of_bounded_mul hw hm (by positivity) hbm
  obtain ⟨hV, hVn⟩ := join_low_memLp_of_bounded_mul hwDt hm (by positivity) hbm
  obtain ⟨hJ, hJn⟩ := join_low_memLp_of_bounded_mul hw hmDt (by positivity) hbmDt
  have hqeq : Q = fun z ↦ m z * W 0 w z := by
    funext z
    simp only [Q, q, m, W, sourceTemporalWeightedProfile, pow_zero, mul_one, Complex.real_smul]
    ring
  have hdeq : QDt = (fun z ↦ m z * W 1 wDt z) + (fun z ↦ mDt z * W 0 w z) := by
    funext z
    simp only [QDt, qDt, m, mDt, W, sourceTemporalWeightedProfile, Pi.add_apply,
      pow_one, pow_zero, mul_one, Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [hqeq, hdeq]
  refine ⟨hQ, hV.add hJ, ?_⟩
  calc
    _ ≤ (2 + C₀) * lpNorm (W 0 w) 2 ν +
        ((2 + C₀) * lpNorm (W 1 wDt) 2 ν + (Cp + C₁) * lpNorm (W 0 w) 2 ν) :=
      add_le_add hQn ((lpNorm_add_le hV fact_one_le_two_ennreal.elim).trans (add_le_add hVn hJn))
    _ = (2 + C₀ + (Cp + C₁)) * lpNorm (W 0 w) 2 ν +
          (2 + C₀) * lpNorm (W 1 wDt) 2 ν := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (add_nonneg hCp hC₁)) lpNorm_nonneg)

end NLW
