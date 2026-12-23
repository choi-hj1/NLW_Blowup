module

public import NLW.Scalar.LevelPhysicalCutoff

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelPhysicalTests

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Off-diagonal truncation in the physical level commutator -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "norm₂" => fun (f : Space → ℂ) ↦ lpNorm f 2 volume

/-- The Fourier bound from scaled-frequency integration by parts also allows
amplitudes depending separately on the two positions. The loss counts
reciprocal powers of the scale, including the volume factor in dimension three. -/
theorem norm_scaled_offDiagonal_fourier_le {S : Set Space} (hS : IsCompact S)
    {H ρ B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hB : 0 ≤ B)
    {m d loss : ℕ} (hm : m + loss + 8 ≤ 2 * d)
    {b : Space → Space → Space → ℂ}
    (hs : ∀ x y, ContDiff ℝ (2 * d : ℕ) (b x y))
    (hc : ∀ x y, tsupport (b x y) ⊆ S)
    (hb : ∀ j ≤ 2 * d, ∀ x y ξ, ‖iteratedFDeriv ℝ j (b x y) ξ‖ ≤ B)
    (hz : ∀ x y, ‖x - y‖ < ρ → b x y = 0) (x y : Space) :
    ‖(H ^ (loss + 3))⁻¹ • 𝓕⁻ (b x y) (H⁻¹ • (x - y))‖ ≤
      (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + loss + 3)) *
        H ^ m * japaneseBracket (x - y) ^ (-5 : ℤ) := by
  let χ : Space → ℝ := fun z ↦ if ‖z‖ < ρ then 1 else 0
  have hχ (z : Space) : χ z ∈ Icc (0 : ℝ) 1 := by
    by_cases h : ‖z‖ < ρ <;> simp [χ, h]
  have hn (z : Space) (hz : ‖z‖ < ρ) : χ z = 1 := ite_eq_left hz
  have h := norm_levelKernelTruncation_le hS hH hH₁ hρ hB hχ hn hm
    (b := fun _ ↦ b x y) (fun _ ↦ hs x y) (fun _ ↦ hc x y)
    (fun j hj _ ξ ↦ hb j hj x y ξ) x y
  have he : (H ^ (loss + 3))⁻¹ • 𝓕⁻ (b x y) (H⁻¹ • (x - y)) =
      -(H ^ loss)⁻¹ • levelKernelTruncation H χ (fun _ ↦ b x y) x y := by
    by_cases hnear : ‖x - y‖ < ρ
    · rw [hz x y hnear, Real.fourierInv_eq, show (∫ v : Space, Real.fourierChar (inner ℝ v (H⁻¹ • (x - y))) •
          (0 : Space → ℂ) v) = 0 by simp, smul_zero, levelKernelTruncation,
        hn _ hnear, sub_self, zero_mul, zero_smul, smul_zero]
    · simp only [levelKernelTruncation, χ, ite_eq_right hnear, zero_sub, smul_smul]
      congr 1
      rw [pow_add, mul_inv]
      ring
  rw [he, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity : 0 ≤ (H ^ loss)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  rw [pow_add H m loss]
  field_simp [hH.ne']

/-- An integrable relative-position majorant yields a Fourier-slice L² bound
for a spatial kernel acting on an integrable L² input. -/
theorem offDiagonal_kernel_fourier_bound {k : Space → Space → ℂ} {A : ℝ}
    (hA : 0 ≤ A) (hk : Measurable (Function.uncurry k))
    (hmajor : ∀ x y, ‖k x y‖ ≤ A * japaneseBracket (x - y) ^ (-5 : ℤ))
    {u : Space → ℂ} (hu : Measurable u) (hu₁ : Integrable u) (hu₂ : MemLp u 2 volume) :
    let e := fun x ↦ ∫ y, k x y * u y
    Integrable e ∧ MemLp (𝓕 e) 2 volume ∧
      norm₂ (𝓕 e) ≤ A * weylMomentConstant * norm₂ u := by
  intro e
  let M (z : Space) := A * japaneseBracket z ^ (-5 : ℤ)
  have hM₀ (z : Space) : 0 ≤ M z :=
    mul_nonneg hA (zpow_nonneg (japaneseBracket_pos z).le _)
  have hM : Integrable M := integrable_weyl_moment_majorant.const_mul A
  have hprod : Integrable (fun q : Space × Space ↦ k q.1 q.2 * u q.2)
      ((volume : Measure Space).prod volume) := by
    apply Integrable.mono (hu₁.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hM)
      ((hk.mul (hu.comp measurable_snd)).aestronglyMeasurable)
    exact .of_forall fun ⟨x, y⟩ ↦ by
      change ‖k x y * u y‖ ≤ ‖‖u y‖ * M (x - y)‖
      rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hM₀ _)), mul_comm ‖u y‖]
      exact mul_le_mul_of_nonneg_right (hmajor x y) (norm_nonneg _)
  let K (x z : Space) := k x (x - z) * u (x - z)
  have hKm : Measurable (Function.uncurry K) :=
    (hk.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))).mul
      (hu.comp (measurable_fst.sub measurable_snd))
  have hdom (x z : Space) : ‖K x z‖ ≤ M z * ‖u (x - z)‖ := by
    have h := hmajor x (x - z)
    rw [sub_sub_cancel] at h
    exact (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  obtain ⟨_, he₂, heN⟩ := memLp_integral_of_norm_le_shift (μ := (volume : Measure Space))
    hKm.aestronglyMeasurable hM (.of_forall hM₀) hu₂ (.of_forall fun x ↦ .of_forall (hdom x))
  have heq : (fun x ↦ ∫ z, K x z) = e :=
    funext fun x ↦ integral_sub_left_eq_self (fun y ↦ k x y * u y) volume x
  rw [heq] at he₂ heN
  obtain ⟨hf, hnorm⟩ := memLp_fourier_and_lpNorm_eq hprod.integral_prod_left he₂
  refine ⟨hprod.integral_prod_left, hf, hnorm.trans_le (heN.trans_eq ?_)⟩
  rw [integral_const_mul]
  rfl

/-- Derivative amplitudes with a fixed loss in reciprocal scale retain any
required power of the scale in the Fourier-slice operator norm. -/
theorem scaled_offDiagonal_fourier_bound {S : Set Space} (hS : IsCompact S)
    {H ρ B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hρ : 0 < ρ) (hB : 0 ≤ B)
    {m d loss : ℕ} (hm : m + loss + 8 ≤ 2 * d)
    {b : Space → Space → Space → ℂ}
    (hbm : Measurable (fun q : (Space × Space) × Space ↦ b q.1.1 q.1.2 q.2))
    (hs : ∀ x y, ContDiff ℝ (2 * d : ℕ) (b x y))
    (hc : ∀ x y, tsupport (b x y) ⊆ S)
    (hb : ∀ j ≤ 2 * d, ∀ x y ξ, ‖iteratedFDeriv ℝ j (b x y) ξ‖ ≤ B)
    (hz : ∀ x y, ‖x - y‖ < ρ → b x y = 0)
    {u : Space → ℂ} (hu : Measurable u) (hu₁ : Integrable u) (hu₂ : MemLp u 2 volume) :
    let e := fun x ↦ ∫ y, ((H ^ (loss + 3))⁻¹ • 𝓕⁻ (b x y) (H⁻¹ • (x - y))) * u y
    Integrable e ∧ MemLp (𝓕 e) 2 volume ∧
      norm₂ (𝓕 e) ≤
        (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + loss + 3) *
          weylMomentConstant) * H ^ m * norm₂ u := by
  let A := (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + loss + 3)) * H ^ m
  have hA : 0 ≤ A := by
    unfold A compactFourierDecayConstant
    positivity
  have hk : Measurable (Function.uncurry
      (fun x y ↦ (H ^ (loss + 3))⁻¹ • 𝓕⁻ (b x y) (H⁻¹ • (x - y)))) := by
    let amp : (Space × Space) × Space → ℂ := fun q ↦
      (Real.fourierChar (inner ℝ q.2 (H⁻¹ • (q.1.1 - q.1.2))) : ℂ) * b q.1.1 q.1.2 q.2
    have hphase : Measurable (fun r : ℝ ↦ (Real.fourierChar r : ℂ)) :=
      (continuous_subtypeVal.comp Real.continuous_fourierChar).measurable
    have hrel : Measurable (fun q : (Space × Space) × Space ↦ H⁻¹ • (q.1.1 - q.1.2)) :=
      (continuous_const_smul H⁻¹).measurable.comp (measurable_fst.fst.sub measurable_fst.snd)
    have hamp : Measurable amp := (hphase.comp ((continuous_inner (𝕜 := ℝ)).measurable.comp (measurable_snd.prodMk hrel))).mul hbm
    have hi : Measurable (fun q : Space × Space ↦ ∫ ξ, amp (q, ξ)) :=
      hamp.stronglyMeasurable.integral_prod_right.measurable
    change Measurable (fun q : Space × Space ↦ (H ^ (loss + 3))⁻¹ •
      𝓕⁻ (b q.1 q.2) (H⁻¹ • (q.1 - q.2)))
    simp only [Real.fourierInv_eq]
    exact (measurable_const (a := (H ^ (loss + 3))⁻¹)).smul hi
  obtain ⟨he, he₂, heN⟩ := offDiagonal_kernel_fourier_bound hA hk
    (norm_scaled_offDiagonal_fourier_le hS hH hH₁ hρ hB hm hs hc hb hz) hu hu₁ hu₂
  refine ⟨he, he₂, heN.trans_eq ?_⟩
  dsimp only [A]
  ring

/-- The real difference of the properly supported low kernel and the
untruncated low kernel for the same symbol. -/
@[expose] def levelGapDifferenceKernel (r : ℝ) (p : KS → ℝ) : KS → ℝ :=
  physicalLevelWeylKernel (levelMidpointDiagonal r) p -
    physicalLevelWeylKernel (fun _ ↦ 1) p

private theorem kernel_mul_slice_integrable {k : KS → ℝ} {w : ST → ℝ}
    (hk : Continuous k) (hw : Continuous w) (hwc : HasCompactSupport w) (z : ST) :
    Integrable (fun y ↦ k (z, y) * w (z.1, y)) := by
  apply ((hk.comp (continuous_const.prodMk continuous_id)).mul
    (hw.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
  intro y hy
  by_contra hn
  have hz : (z.1, y) ∉ tsupport w := fun h ↦ hn ⟨(z.1, y), h, rfl⟩
  have hzero : w (z.1, y) = 0 := image_eq_zero_of_notMem_tsupport hz
  exact hy (mul_eq_zero_of_right _ hzero)

private theorem physicalLevelKernelTest_sub_kernel {k l : KS → ℝ} {w : ST → ℝ}
    (hk : Continuous k) (hl : Continuous l) (hw : Continuous w)
    (hwc : HasCompactSupport w) (z : ST) :
    physicalLevelKernelTest (k - l) w z =
      physicalLevelKernelTest k w z - physicalLevelKernelTest l w z := by
  simp only [physicalLevelKernelTest, Pi.sub_apply, sub_mul]
  exact integral_sub (kernel_mul_slice_integrable hk hw hwc z)
    (kernel_mul_slice_integrable hl hw hwc z)

/-- The Fourier replacement identity for compact smooth real tests. The
difference kernel enters the high cutoff with a minus sign. -/
theorem fourier_levelMidpointHighCutoff_eq_untruncated_sub
    {r a : ℝ} {p : KS → ℝ} {w : ST → ℝ}
    (hw : Continuous w) (hwc : HasCompactSupport w)
    (hk : Continuous (physicalLevelWeylKernel (levelMidpointDiagonal r) p))
    (hl : Continuous (physicalLevelWeylKernel (fun _ ↦ 1) p))
    (hproper : Integrable (fun x ↦
      (physicalLevelKernelTest (physicalLevelWeylKernel (levelMidpointDiagonal r) p) w (a, x) : ℂ)))
    (he : Integrable (physicalLevelTruncationError r p a (fun x ↦ (w (a, x) : ℂ))))
    (ξ : Space) :
    let u := fun x ↦ (w (a, x) : ℂ)
    let Q := fun χ x ↦ u x -
      (physicalLevelKernelTest (physicalLevelWeylKernel χ p) w (a, x) : ℂ)
    𝓕 (Q (levelMidpointDiagonal r)) ξ = 𝓕 (Q (fun _ ↦ 1)) ξ -
      𝓕 (physicalLevelTruncationError r p a u) ξ := by
  intro u Q
  have hu : Integrable u := by
    apply (Complex.continuous_ofReal.comp
      (hw.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    intro x hx
    exact ⟨(a, x), subset_tsupport w (fun h ↦ hx (by simp [h])), rfl⟩
  have hi (k : KS → ℝ) (hk : Continuous k) (x : Space) :
      Integrable (fun y ↦ (k ((a, x), y) : ℂ) * u y) := by
    simp only [u, ← Complex.ofReal_mul]
    exact (kernel_mul_slice_integrable hk hw hwc (a, x)).ofReal
  simpa only [Q, physicalLevelKernelTest, u, ← Complex.ofReal_mul, integral_complex_ofReal] using
    fourier_physicalLevel_high_eq_untruncated_sub hu
      (by simpa only [u, ← Complex.ofReal_mul, integral_complex_ofReal, physicalLevelKernelTest]
        using hproper) he (hi _ hk) (hi _ hl) ξ

private theorem hasDerivAt_gapTimeSlice {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (a : ℝ) (x : Space) :
    HasDerivAt (fun b ↦ w (b, x)) (physicalLevelTimeDerivative w (a, x)) a := by
  have he : HasDerivAt (fun b : ℝ ↦ (b, x)) ((1 : ℝ), (0 : Space)) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a x)
  exact (hw.differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a he

/-- In the time-time component of the physical commutator, the proper and
free high cutoffs differ by a second kernel jet on the test and twice a
first kernel jet on the first time derivative of the test. -/
theorem levelMidpointHighCutoff_time_commutator_sub
    {r : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ} {w : ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    let p := physicalLevelMetricComplement H g lo hi
    let Q := levelMidpointHighCutoff r H g lo hi
    let Q₀ := fun (v : ST → ℝ) (z : ST) ↦ v z -
      physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) v z
    let dt := physicalLevelTimeDerivative
    let dd := fun f : ST → ℝ ↦ deriv (fun b ↦ deriv (fun t ↦ f (t, x)) b) a
    let k := levelGapDifferenceKernel r p
    (dd (Q w) - Q (dt (dt w)) (a, x)) - (dd (Q₀ w) - Q₀ (dt (dt w)) (a, x)) =
      -(physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
          w (a, x) +
        2 * physicalLevelKernelTest (levelMidpointTimeDerivative k) (dt w) (a, x)) := by
  intro p Q Q₀ dt dd k
  let l := physicalLevelWeylKernel (fun _ ↦ 1) p
  let j := levelMidpointLowKernel r H g lo hi
  let T := levelMidpointTimeDerivative
  have hpc := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hps (a : ℝ) := physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi a
  have hl : ContDiff ℝ ∞ l := contDiff_physicalLevelWeylKernel contDiff_const hpc hps
  have hj : ContDiff ℝ ∞ j := contDiff_levelMidpointLowKernel hH hHp hg hc hEll hlo hhi
  have hwd := physicalLevelTimeDerivative_test hw
  have hwdc : HasCompactSupport (dt w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hwd.2
  have hd₀ (b : ℝ) : deriv (fun t ↦ Q₀ w (t, x)) b =
      dt w (b, x) - deriv (fun t ↦ physicalLevelKernelTest l w (t, x)) b := by
    have h := (hasDerivAt_physicalLevelKernelTest_time hl hw hwc b x)
    exact ((hasDerivAt_gapTimeSlice hw b x).sub h).deriv.trans
      (congrArg (dt w (b, x) - ·) h.deriv.symm)
  have hdd₀ : dd (Q₀ w) - Q₀ (dt (dt w)) (a, x) =
      -(physicalLevelKernelTest (T (T l)) w (a, x) +
        2 * physicalLevelKernelTest (T l) (dt w) (a, x)) := by
    dsimp only [dd]
    rw [funext hd₀]
    have hd := ((hasDerivAt_gapTimeSlice hwd.1 a x).sub
      (hasDerivAt_deriv_physicalLevelKernelTest_time hl hw hwc a x)).deriv
    change deriv (fun b ↦ dt w (b, x) -
      deriv (fun t ↦ physicalLevelKernelTest l w (t, x)) b) a = _ at hd
    rw [hd]
    dsimp only [Q₀]
    ring
  have hdd : dd (Q w) = Q (dt (dt w)) (a, x) -
      (physicalLevelKernelTest (T (T j)) w (a, x) +
        2 * physicalLevelKernelTest (T j) (dt w) (a, x)) :=
    (hasDerivAt_deriv_levelMidpointHighCutoff_time (r := r) hH hHp hg hc hEll hlo hhi
      hw hwc a x).deriv
  have hsub {f g : KS → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      T (f - g) = T f - T g := by
    funext z
    have hd (q : KS → ℝ) (hq : ContDiff ℝ ∞ q) :
        DifferentiableAt ℝ (fun b ↦ q ((b, z.1.2), z.2)) z.1.1 :=
      (hq.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable
        (by simp) _
    exact ((hd f hf).hasDerivAt.sub (hd g hg).hasDerivAt).deriv
  have htk : T k = T j - T l := hsub hj hl
  have httk : T (T k) = T (T j) - T (T l) := by
    rw [htk, hsub (contDiff_levelMidpointTimeDerivative hj)
      (contDiff_levelMidpointTimeDerivative hl)]
  change _ = -(physicalLevelKernelTest (T (T k)) w (a, x) +
    2 * physicalLevelKernelTest (T k) (dt w) (a, x))
  rw [hdd₀, hdd, httk, htk,
    physicalLevelKernelTest_sub_kernel
      (contDiff_levelMidpointTimeDerivative (contDiff_levelMidpointTimeDerivative hj)).continuous
      (contDiff_levelMidpointTimeDerivative (contDiff_levelMidpointTimeDerivative hl)).continuous
      hw.continuous hwc,
    physicalLevelKernelTest_sub_kernel (contDiff_levelMidpointTimeDerivative hj).continuous
      (contDiff_levelMidpointTimeDerivative hl).continuous hwd.1.continuous hwdc]
  ring

/-- Spatial integration by parts moves an input derivative to the kernel,
including any coefficient multiplied into its input-position dependence. -/
theorem integral_levelGap_mul_fderiv_eq_neg {k w : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (v : Space) :
    (∫ y, k y * fderiv ℝ w y v) = -(∫ y, fderiv ℝ k y v * w y) := by
  have cont {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
      Continuous (fun y ↦ fderiv ℝ f y v) :=
    ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((cont hk).mul hw.continuous).integrable_of_hasCompactSupport hwc.mul_left
  · exact (hk.continuous.mul (cont hw)).integrable_of_hasCompactSupport (hwc.fderiv_apply ℝ v).mul_left
  · exact (hk.continuous.mul hw.continuous).integrable_of_hasCompactSupport hwc.mul_left
  · exact fun x _ ↦ hk.differentiable (by simp) x
  · exact fun x _ ↦ hw.differentiable (by simp) x

/-- Two input spatial derivatives can be moved across the integral in
reverse order, with positive sign. -/
theorem integral_levelGap_mul_fderiv_fderiv_eq {k w : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (u v : Space) :
    (∫ y, k y * fderiv ℝ (fun z ↦ fderiv ℝ w z v) y u) =
      ∫ y, fderiv ℝ (fun z ↦ fderiv ℝ k z u) y v * w y := by
  rw [integral_levelGap_mul_fderiv_eq_neg hk
      ((hw.fderiv_right (by simp)).clm_apply contDiff_const) (hwc.fderiv_apply ℝ v),
    integral_levelGap_mul_fderiv_eq_neg
      ((hk.fderiv_right (by simp)).clm_apply contDiff_const) hw hwc, neg_neg]

/-- The two kernel actions on the displacement and first time derivative
cost (H^3(X_a+Y_a)) at any exponent above the base exponent. The constant
only uses the off-diagonal majorants and is independent of the ramp or weight starts. -/
theorem levelGap_kernel_pair_reweight {n : ℕ} {H A : ℝ} (hA : 0 ≤ A)
    (hH : 0 < H) (hsmall : H ≤ Real.exp (-1))
    {k l : Space → Space → ℂ}
    (hk : Measurable (Function.uncurry k)) (hl : Measurable (Function.uncurry l))
    (hK : ∀ x y, ‖k x y‖ ≤ A * H ^ (n + 5) * japaneseBracket (x - y) ^ (-5 : ℤ))
    (hL : ∀ x y, ‖l x y‖ ≤ A * H ^ (n + 5) * japaneseBracket (x - y) ^ (-5 : ℤ))
    {u v : Space → ℂ}
    (hu : Measurable u) (hv : Measurable v) (hu₁ : Integrable u) (hv₁ : Integrable v)
    (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume)
    {levels : Finset ℕ} (hn : levels.card = n)
    {K Δ : ℕ → ℝ} {F₀ F C θ : ℝ} (hF : F₀ ≤ F) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hcap : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    {U : Space → ℂ}
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • 𝓕 u ξ)) 2 volume)
    (hvel : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • 𝓕 v ξ) 2 volume)
    (hsrc : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume) :
    let E := fun x ↦ θ • ((∫ y, k x y * u y) + (∫ y, l x y * v y))
    Integrable E ∧ MemLp (𝓕 E) 2 volume ∧ Real.exp (-F) * norm₂ (𝓕 E) ≤
      (2 * A * weylMomentConstant) * H ^ 3 *
        (annularTailX levels K Δ F₀ C H (𝓕 u) (𝓕 v) + annularTailY levels K Δ F₀ C H U) := by
  intro E
  let e₁ := fun x ↦ ∫ y, k x y * u y
  let e₂ := fun x ↦ ∫ y, l x y * v y
  have hAH : 0 ≤ A * H ^ (n + 5) := by positivity
  have hM : 0 ≤ weylMomentConstant := integral_nonneg
    (fun x ↦ zpow_nonneg (japaneseBracket_pos x).le _)
  obtain ⟨he₁, he₁L, he₁N⟩ := offDiagonal_kernel_fourier_bound hAH hk hK hu hu₁ hu₂
  obtain ⟨he₂, he₂L, he₂N⟩ := offDiagonal_kernel_fourier_bound hAH hl hL hv hv₁ hv₂
  have hE : E = θ • (e₁ + e₂) := rfl
  have hFourier : 𝓕 E = θ • (𝓕 e₁ + 𝓕 e₂) := by
    rw [hE]
    funext ξ
    have hscale (f : Space → ℂ) : 𝓕 (θ • f) ξ = θ • 𝓕 f ξ := by
      simp only [Real.fourier_eq, Pi.smul_apply, smul_comm (Real.fourierChar _) θ, integral_smul]
    rw [hscale, Pi.smul_apply, Pi.add_apply]
    congr 1
    simp only [Real.fourier_eq, Pi.add_apply, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 he₁)
      ((Real.fourierIntegral_convergent_iff ξ).2 he₂)
  have hE₁ : Integrable E := by
    rw [hE]
    exact (he₁.add he₂).smul θ
  have hEL : MemLp (𝓕 E) 2 volume := by
    rw [hFourier]
    exact (he₁L.add he₂L).const_smul θ
  obtain ⟨hw₀, _, _, ht⟩ := annular_tail_reweight 3 hH hsmall hF hcap hw hvel hsrc
  have hwu : norm₂ u = norm₂ (𝓕 u) := (memLp_fourier_and_lpNorm_eq hu₁ hu₂).2.symm
  have hwv : norm₂ v = norm₂ (𝓕 v) := (memLp_fourier_and_lpNorm_eq hv₁ hv₂).2.symm
  have hpoint (ξ : Space) : ‖𝓕 u ξ‖ ≤ ‖japaneseBracket ξ • 𝓕 u ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ)
  have hmass : norm₂ u + norm₂ v ≤ annularTailMass (𝓕 u) (𝓕 v) U := by
    rw [hwu, hwv]
    have hb := lpNorm_mono_real hw₀.norm hpoint (p := 2) (μ := volume)
    rw [lpNorm_norm hw₀.aestronglyMeasurable] at hb
    exact (add_le_add_left hb _).trans (le_add_of_nonneg_right lpNorm_nonneg)
  have hnorm : norm₂ (𝓕 E) ≤
      (A * H ^ (n + 5) * weylMomentConstant) * annularTailMass (𝓕 u) (𝓕 v) U := by
    rw [hFourier]
    change lpNorm (θ • (𝓕 e₁ + 𝓕 e₂)) 2 volume ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hθ.1]
    calc
      _ ≤ norm₂ (𝓕 e₁ + 𝓕 e₂) := mul_le_of_le_one_left lpNorm_nonneg hθ.2
      _ ≤ norm₂ (𝓕 e₁) + norm₂ (𝓕 e₂) := lpNorm_add_le he₁L (by norm_num)
      _ ≤ _ := by
        refine (add_le_add he₁N he₂N).trans ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hmass (mul_nonneg hAH hM)
  rw [hn, show n + 2 + 3 = n + 5 by omega] at ht
  refine ⟨hE₁, hEL, ?_⟩
  calc
    _ ≤ Real.exp (-F) *
        ((A * H ^ (n + 5) * weylMomentConstant) * annularTailMass (𝓕 u) (𝓕 v) U) :=
      mul_le_mul_of_nonneg_left hnorm (Real.exp_pos _).le
    _ = (A * weylMomentConstant) *
        (Real.exp (-F) * H ^ (n + 5) * annularTailMass (𝓕 u) (𝓕 v) U) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (mul_nonneg hA hM)).trans_eq (by ring)

section OscillatoryDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The scaled amplitude after one positional derivative of an inverse
Fourier integral. One inverse power of the scale is factored out. -/
@[expose] def levelGapAmplitudeDeriv (H : ℝ) (L : E →L[ℝ] Space)
    (b : E × Space → ℂ) (v : E) (q : E × Space) : ℂ :=
  H • fderiv ℝ b q (v, 0) + (2 * (Real.pi : ℂ) * Complex.I *
    (inner ℝ q.2 (L v) : ℂ)) * b q

/-- Differentiation in position preserves joint smoothness of the compact
amplitude. -/
theorem contDiff_levelGapAmplitudeDeriv {b : E × Space → ℂ}
    (hb : ContDiff ℝ ∞ b) (H : ℝ) (L : E →L[ℝ] Space) (v : E) :
    ContDiff ℝ ∞ (levelGapAmplitudeDeriv H L b v) := by
  have hi : ContDiff ℝ ∞ (fun q : E × Space ↦ (inner ℝ q.2 (L v) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.inner ℝ contDiff_const)
  exact (((hb.fderiv_right (by simp)).clm_apply contDiff_const).const_smul H).add
    ((contDiff_const.mul hi).mul hb)

/-- The positional derivative preserves zeros that hold locally in the
positional parameter at the given frequency. -/
theorem levelGapAmplitudeDeriv_eq_zero {b : E × Space → ℂ} (hb : Differentiable ℝ b)
    {z : E} {ξ : Space} (h : (fun z' ↦ b (z', ξ)) =ᶠ[𝓝 z] fun _ ↦ 0)
    (H : ℝ) (L : E →L[ℝ] Space) (v : E) :
    levelGapAmplitudeDeriv H L b v (z, ξ) = 0 := by
  have hcomp := (hb (z, ξ)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const ξ z))
  have hzero := hcomp.congr_of_eventuallyEq h.symm
  have he := congrArg (fun D : E →L[ℝ] ℂ ↦ D v) (hzero.unique (hasFDerivAt_const 0 z))
  change fderiv ℝ b (z, ξ) (v, 0) = 0 at he
  simp only [levelGapAmplitudeDeriv, he, h.eq_of_nhds, smul_zero, mul_zero, add_zero]

private theorem gapPhase_algebra {H : ℝ} (hH : 0 < H) (t : ℝ) (p b db : ℂ) :
    p * db + (2 * (Real.pi : ℂ) * Complex.I * p) * ((H⁻¹ * t : ℝ) : ℂ) * b =
      H⁻¹ • (p * (H • db + (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * b)) := by
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
  have hHc : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
  field_simp [hHc]

private theorem fderiv_gapPhase_mul {b : E × Space → ℂ} (hb : ContDiff ℝ ∞ b)
    {H : ℝ} (hH : 0 < H) (L : E →L[ℝ] Space) (z v : E) (ξ : Space) :
    fderiv ℝ (fun z ↦ (Real.fourierChar (inner ℝ ξ (H⁻¹ • L z)) : ℂ) * b (z, ξ)) z v =
      H⁻¹ • ((Real.fourierChar (inner ℝ ξ (H⁻¹ • L z)) : ℂ) *
        levelGapAmplitudeDeriv H L b v (z, ξ)) := by
  let l : E →L[ℝ] ℝ := (innerSL ℝ ξ).comp (H⁻¹ • L)
  have h₁ := (Real.hasDerivAt_fourierChar (l z)).hasFDerivAt.comp z l.hasFDerivAt
  have h₂ := (hb.differentiable (by simp) (z, ξ)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).prodMk (hasFDerivAt_const ξ z))
  change HasFDerivAt (fun z ↦ (Real.fourierChar (inner ℝ ξ (H⁻¹ • L z)) : ℂ)) _ z at h₁
  have h₃ := h₁.mul h₂
  change HasFDerivAt (fun z ↦ (Real.fourierChar (inner ℝ ξ (H⁻¹ • L z)) : ℂ) * b (z, ξ)) _ z at h₃
  rw [h₃.fderiv]
  let c : ℂ := Real.fourierChar (l z)
  let db : ℂ := fderiv ℝ b (z, ξ) (v, 0)
  change c * db + b (z, ξ) * (l v • (2 * (Real.pi : ℂ) * Complex.I * c)) =
    H⁻¹ • (c * (H • db + (2 * (Real.pi : ℂ) * Complex.I * (inner ℝ ξ (L v) : ℂ)) * b (z, ξ)))
  have hl : l v = H⁻¹ * inner ℝ ξ (L v) := by
    change inner ℝ ξ (H⁻¹ • L v) = _
    exact real_inner_smul_right _ _ _
  rw [hl, Complex.real_smul]
  exact (show _ = _ by ring).trans (gapPhase_algebra hH (inner ℝ ξ (L v)) c (b (z, ξ)) db)

private theorem fderiv_gapIntegral_apply {f : E → Space → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) {S : Set Space} (hS : IsCompact S)
    (hs : ∀ z ξ, ξ ∉ S → f z ξ = 0) (z v : E) (C : ℝ) :
    fderiv ℝ (fun z ↦ C • ∫ ξ, f z ξ) z v =
      C • ∫ ξ in S, fderiv ℝ (fun z ↦ f z ξ) z v := by
  have hInt := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := f) (x₀ := z)
    univ_mem hS hS.measure_ne_top Subset.rfl
    (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn
  let j (y : Space) (z : E) := f z y
  have hswap : ContDiff ℝ ∞ (Function.uncurry j) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  have hcont := hswap.fderiv (contDiff_const (c := z)) (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)
  have hI : IntegrableOn (fun ξ ↦ fderiv ℝ (fun z ↦ f z ξ) z) S :=
    hcont.continuous.continuousOn.integrableOn_compact hS
  have hfull : (fun z ↦ ∫ ξ in S, f z ξ) = (fun z ↦ ∫ ξ, f z ξ) :=
    funext fun z ↦ setIntegral_eq_integral_of_forall_compl_eq_zero (hs z)
  rw [hfull] at hInt
  change fderiv ℝ (C • (fun z ↦ ∫ ξ, f z ξ)) z v = _
  rw [(hInt.const_smul C).fderiv]
  change C • (∫ ξ in S, fderiv ℝ (fun z ↦ f z ξ) z) v = _
  rw [ContinuousLinearMap.integral_apply hI]

private theorem contDiff_gapFourierChar :
    ContDiff ℝ ∞ (fun t : ℝ ↦ (Real.fourierChar t : ℂ)) := by
  simp only [Real.fourierChar_apply]
  exact Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const (c := 2 * Real.pi)).mul contDiff_id)).mul contDiff_const)

/-- Differentiating the scaled inverse Fourier kernel under its compact
frequency integral gives the actual differentiated amplitude. -/
theorem fderiv_scaled_inverse_fourier_apply {b : E × Space → ℂ}
    (hb : ContDiff ℝ ∞ b) {S : Set Space} (hS : IsCompact S)
    (hs : ∀ z ξ, ξ ∉ S → b (z, ξ) = 0)
    {H : ℝ} (hH : 0 < H) (L : E →L[ℝ] Space) (z v : E) (loss : ℕ) :
    fderiv ℝ (fun z ↦ (H ^ (loss + 3))⁻¹ •
      𝓕⁻ (fun ξ ↦ b (z, ξ)) (H⁻¹ • L z)) z v =
      (H ^ (loss + 1 + 3))⁻¹ •
        𝓕⁻ (fun ξ ↦ levelGapAmplitudeDeriv H L b v (z, ξ)) (H⁻¹ • L z) := by
  let phase (q : E × Space) : ℝ := inner ℝ q.2 (H⁻¹ • L q.1)
  let f (z : E) (ξ : Space) : ℂ := (Real.fourierChar (phase (z, ξ)) : ℂ) * b (z, ξ)
  have hphase : ContDiff ℝ ∞ phase :=
    contDiff_snd.inner ℝ ((L.contDiff.comp contDiff_fst).const_smul H⁻¹)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := (contDiff_gapFourierChar.comp hphase).mul hb
  have hfs (z : E) (ξ : Space) (hξ : ξ ∉ S) : f z ξ = 0 :=
    mul_eq_zero_of_right _ (hs z ξ hξ)
  simp only [Real.fourierInv_eq]
  change fderiv ℝ (fun z ↦ (H ^ (loss + 3))⁻¹ • ∫ ξ, f z ξ) z v = _
  rw [fderiv_gapIntegral_apply hf hS hfs]
  let g (ξ : Space) : ℂ :=
    (Real.fourierChar (phase (z, ξ)) : ℂ) * levelGapAmplitudeDeriv H L b v (z, ξ)
  have hd (ξ : Space) : fderiv ℝ (fun z ↦ f z ξ) z v = H⁻¹ • g ξ :=
    fderiv_gapPhase_mul hb hH L z v ξ
  have hz (ξ : Space) (hξ : ξ ∉ S) : g ξ = 0 :=
    mul_eq_zero_of_right _ (levelGapAmplitudeDeriv_eq_zero (hb.differentiable (by simp))
      (.of_forall fun z' ↦ hs z' ξ hξ) H L v)
  have hi : (∫ ξ in S, fderiv ℝ (fun z ↦ f z ξ) z v) = H⁻¹ • ∫ ξ, g ξ := by
    simp only [hd, integral_smul, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  rw [hi, smul_smul]
  rw [show (H ^ (loss + 3))⁻¹ * H⁻¹ = (H ^ (loss + 1 + 3))⁻¹ by
    have hp : H ^ (loss + 1 + 3) = H ^ (loss + 3) * H :=
      (congrArg (fun n : ℕ ↦ H ^ n) (by omega : loss + 1 + 3 = (loss + 3) + 1)).trans
        (pow_succ H (loss + 3))
    rw [hp, mul_inv]]
  rfl

end OscillatoryDerivative

/-- The relative position, viewed as a linear argument of the inverse
Fourier transform. -/
@[expose] def levelGapRelativePosition : Space × Space →L[ℝ] Space :=
  ContinuousLinearMap.fst ℝ Space Space - ContinuousLinearMap.snd ℝ Space Space

/-- The scaled symbol of the physical difference kernel includes the factor
from removing the diagonal cutoff. -/
@[expose] def levelGapDifferenceAmplitude (H r a : ℝ) (p : KS → ℝ)
    (q : (Space × Space) × Space) : ℂ :=
  (levelMidpointDiagonal r (q.1.1 - q.1.2) - 1) •
    (p ((a, (1 / 2 : ℝ) • (q.1.1 + q.1.2)), H⁻¹ • q.2) : ℂ)

/-- The physical difference is the genuinely scaled inverse Fourier kernel
of its explicit amplitude. -/
theorem levelGapDifferenceKernel_eq_scaled_inverse_fourier {H : ℝ} (hH : 0 < H)
    {p : KS → ℝ} (hP : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ))) (r a : ℝ) (z : Space × Space) :
    (levelGapDifferenceKernel r p ((a, z.1), z.2) : ℂ) =
      (H ^ 3)⁻¹ • 𝓕⁻ (fun ξ ↦ levelGapDifferenceAmplitude H r a p (z, ξ))
        (H⁻¹ • levelGapRelativePosition z) := by
  simp only [levelGapDifferenceKernel, Pi.sub_apply, Complex.ofReal_sub]
  rw [physicalLevelWeylKernel_sub_untruncated_eq hH _ hP hEven]
  simp only [levelKernelTruncation, levelGapDifferenceAmplitude, levelGapRelativePosition,
    Real.fourierInv_eq, smul_comm (Real.fourierChar _), integral_smul, smul_smul,
    mul_comm]
  rfl

/-- Frequency amplitudes for successive derivatives in either position.
The head of the list is the outermost derivative. -/
@[expose] def levelGapAmplitudeJet (H : ℝ) (L : Space × Space →L[ℝ] Space)
    (b : (Space × Space) × Space → ℂ) :
    List (Space × Space) → (Space × Space) × Space → ℂ
  | [] => b
  | v :: vs => levelGapAmplitudeDeriv H L (levelGapAmplitudeJet H L b vs) v

/-- The corresponding positional derivatives of a kernel. -/
@[expose] def levelGapKernelJet (k : Space × Space → ℂ) :
    List (Space × Space) → Space × Space → ℂ
  | [] => k
  | v :: vs => fun z ↦ fderiv ℝ (levelGapKernelJet k vs) z v

/-- All position jets retain the same compact frequency support, and vanish
where the original amplitude is zero on a neighborhood in position. -/
theorem levelGapAmplitudeJet_properties (H : ℝ) (L : Space × Space →L[ℝ] Space)
    {b : (Space × Space) × Space → ℂ} (hb : ContDiff ℝ ∞ b)
    (vs : List (Space × Space)) :
    ContDiff ℝ ∞ (levelGapAmplitudeJet H L b vs) ∧
      (∀ z ξ, (fun z' ↦ b (z', ξ)) =ᶠ[𝓝 z] (fun _ ↦ 0) →
        levelGapAmplitudeJet H L b vs (z, ξ) = 0) := by
  induction vs with
  | nil => exact ⟨hb, fun _ _ h ↦ h.eq_of_nhds⟩
  | cons v vs ih =>
    refine ⟨contDiff_levelGapAmplitudeDeriv ih.1 H L v, fun z ξ h ↦ ?_⟩
    apply levelGapAmplitudeDeriv_eq_zero (ih.1.differentiable (by simp))
    filter_upwards [eventually_eventually_nhds.mpr h] with z' hz'
    exact ih.2 z' ξ hz'

/-- Positional derivatives of any order are inverse Fourier integrals of
the explicit amplitude jets, with one scale loss per derivative. -/
theorem levelGapKernelJet_eq_scaled_inverse_fourier
    {b : (Space × Space) × Space → ℂ} (hb : ContDiff ℝ ∞ b)
    {S : Set Space} (hS : IsCompact S) (hs : ∀ z ξ, ξ ∉ S → b (z, ξ) = 0)
    {H : ℝ} (hH : 0 < H) (L : Space × Space →L[ℝ] Space) (vs : List (Space × Space)) :
    levelGapKernelJet (fun z ↦ (H ^ 3)⁻¹ • 𝓕⁻ (fun ξ ↦ b (z, ξ)) (H⁻¹ • L z)) vs =
      fun z ↦ (H ^ (vs.length + 3))⁻¹ •
        𝓕⁻ (fun ξ ↦ levelGapAmplitudeJet H L b vs (z, ξ)) (H⁻¹ • L z) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hbJ := levelGapAmplitudeJet_properties H L hb vs
    funext z
    simp only [levelGapKernelJet, ih, List.length_cons, levelGapAmplitudeJet]
    exact fderiv_scaled_inverse_fourier_apply hbJ.1 hS
      (fun z ξ hξ ↦ hbJ.2 z ξ (.of_forall fun z' ↦ hs z' ξ hξ)) hH L z v vs.length

/-- Scaled-frequency integration by parts also bounds the position jets of
the difference kernel with a coefficient inside the derivatives. In
particular this is the form produced by transferring input derivatives. -/
theorem norm_levelGapDifferenceKernelJet_mul_le {S : Set Space} (hS : IsCompact S)
    {H r a B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : 0 < r) (hB : 0 ≤ B)
    {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hP : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hS₀ : ∀ z ξ, ξ ∉ S → p ((a, z), H⁻¹ • ξ) = 0)
    {c : Space × Space → ℝ} (hc : ContDiff ℝ ∞ c)
    (vs : List (Space × Space)) {m d : ℕ} (hd : m + vs.length + 8 ≤ 2 * d)
    (hjet : ∀ j ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ j
      (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition
        (fun q ↦ c q.1 • levelGapDifferenceAmplitude H r a p q) vs (z, η)) ξ‖ ≤ B)
    (x y : Space) :
    ‖levelGapKernelJet (fun z ↦ c z • (levelGapDifferenceKernel r p ((a, z.1), z.2) : ℂ))
        vs (x, y)‖ ≤
      (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + vs.length + 3)) *
        H ^ m * japaneseBracket (x - y) ^ (-5 : ℤ) := by
  let b : (Space × Space) × Space → ℂ := fun q ↦
    c q.1 • levelGapDifferenceAmplitude H r a p q
  let J := levelGapAmplitudeJet H levelGapRelativePosition b vs
  have hbc : ContDiff ℝ ∞ b :=
    (hc.comp contDiff_fst).smul
      ((((contDiff_levelMidpointDiagonal r).comp (contDiff_fst.fst.sub contDiff_fst.snd)).sub
        contDiff_const).smul
        (Complex.ofRealCLM.contDiff.comp (hp.comp
          ((contDiff_const.prodMk ((contDiff_fst.fst.add contDiff_fst.snd).const_smul (1 / 2))).prodMk
            (contDiff_snd.const_smul H⁻¹)))))
  have hbs (z : Space × Space) (ξ : Space) (hξ : ξ ∉ S) : b (z, ξ) = 0 := by
    simp only [b, levelGapDifferenceAmplitude, hS₀ _ _ hξ, Complex.ofReal_zero, smul_zero]
  have hJ := levelGapAmplitudeJet_properties H levelGapRelativePosition hbc vs
  have hJc (x y : Space) : ContDiff ℝ (2 * d : ℕ) (fun ξ ↦ J ((x, y), ξ)) :=
    (hJ.1.comp (contDiff_const.prodMk contDiff_id)).of_le
      (WithTop.coe_le_coe.mpr (le_top : ((2 * d : ℕ) : WithTop ℕ) ≤ ⊤))
  have hJs (x y : Space) : tsupport (fun ξ ↦ J ((x, y), ξ)) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro ξ hξ
    by_contra hξS
    exact hξ (hJ.2 _ _ (.of_forall fun z ↦ hbs z ξ hξS))
  have hJz (x y : Space) (hxy : ‖x - y‖ < r / 2) :
      (fun ξ ↦ J ((x, y), ξ)) = 0 := by
    have hn : ∀ᶠ z : Space × Space in 𝓝 (x, y), ‖z.1 - z.2‖ < r / 2 :=
      (isOpen_lt (continuous_fst.sub continuous_snd).norm continuous_const).mem_nhds hxy
    funext ξ
    exact hJ.2 _ _ (hn.mono fun z hz ↦ by
      simp only [b, levelGapDifferenceAmplitude, levelMidpointDiagonal_eq_one hr hz.le,
        sub_self, zero_smul, smul_zero])
  have hrepr (z : Space × Space) :
      c z • (levelGapDifferenceKernel r p ((a, z.1), z.2) : ℂ) =
        (H ^ 3)⁻¹ • 𝓕⁻ (fun ξ ↦ b (z, ξ)) (H⁻¹ • levelGapRelativePosition z) := by
    rw [levelGapDifferenceKernel_eq_scaled_inverse_fourier hH hP hEven]
    simp only [Real.fourierInv_eq, b, smul_comm (Real.fourierChar _), integral_smul]
    exact smul_comm (c z) ((H ^ 3)⁻¹) _
  rw [funext hrepr, levelGapKernelJet_eq_scaled_inverse_fourier hbc hS hbs hH]
  exact norm_scaled_offDiagonal_fourier_le hS hH hH₁ (half_pos hr) hB hd hJc hJs
    (fun j hj x y ξ ↦ hjet j hj (x, y) ξ) hJz x y

/-- The differentiated, diagonally truncated physical kernel has arbitrary
order decay on a slice, quantified by finite frequency seminorms of its
explicit differentiated amplitude. -/
theorem norm_levelGapDifferenceKernelJet_le {S : Set Space} (hS : IsCompact S)
    {H r a B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : 0 < r) (hB : 0 ≤ B)
    {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hP : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hS₀ : ∀ z ξ, ξ ∉ S → p ((a, z), H⁻¹ • ξ) = 0)
    (vs : List (Space × Space)) {m d : ℕ} (hd : m + vs.length + 8 ≤ 2 * d)
    (hjet : ∀ j ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ j
      (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition
        (levelGapDifferenceAmplitude H r a p) vs (z, η)) ξ‖ ≤ B)
    (x y : Space) :
    ‖levelGapKernelJet (fun z ↦ (levelGapDifferenceKernel r p ((a, z.1), z.2) : ℂ))
        vs (x, y)‖ ≤
      (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + vs.length + 3)) *
        H ^ m * japaneseBracket (x - y) ^ (-5 : ℤ) := by
  simpa only [one_smul] using norm_levelGapDifferenceKernelJet_mul_le hS hH hH₁ hr hB hp hP
    hEven hS₀ (c := fun _ ↦ 1) contDiff_const vs hd
    (by simpa only [one_smul] using hjet) x y

/-- The Fourier-slice truncation bound for a physical kernel jet, including
a coefficient differentiated together with the kernel. -/
theorem physical_level_fourier_truncation_jet_bound {S : Set Space} (hS : IsCompact S)
    {H r a B : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hr : 0 < r) (hB : 0 ≤ B)
    {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hps : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hS₀ : ∀ z ξ, ξ ∉ S → p ((a, z), H⁻¹ • ξ) = 0)
    {c : Space × Space → ℝ} (hc : ContDiff ℝ ∞ c)
    (vs : List (Space × Space)) {m d : ℕ} (hd : m + vs.length + 8 ≤ 2 * d)
    (hjet : ∀ j ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ j
      (fun η ↦ levelGapAmplitudeJet H levelGapRelativePosition
        (fun q ↦ c q.1 • levelGapDifferenceAmplitude H r a p q) vs (z, η)) ξ‖ ≤ B)
    {u : Space → ℂ} (hu : Measurable u) (hu₁ : Integrable u) (hu₂ : MemLp u 2 volume) :
    let k := levelGapKernelJet (fun z ↦ c z • (levelGapDifferenceKernel r p ((a, z.1), z.2) : ℂ)) vs
    let e := fun x ↦ ∫ y, k (x, y) * u y
    Integrable e ∧ MemLp (𝓕 e) 2 volume ∧
      norm₂ (𝓕 e) ≤
        (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + vs.length + 3) *
          weylMomentConstant) * H ^ m * norm₂ u := by
  intro k e
  have hkc : ContDiff ℝ ∞ (levelGapDifferenceKernel r p) :=
    (contDiff_physicalLevelWeylKernel (contDiff_levelMidpointDiagonal r) hp hps).sub
      (contDiff_physicalLevelWeylKernel contDiff_const hp hps)
  have hjc : ContDiff ℝ ∞ k := by
    have h₀ : ContDiff ℝ ∞
        (fun z : Space × Space ↦ c z • (levelGapDifferenceKernel r p ((a, z.1), z.2) : ℂ)) :=
      hc.smul (Complex.ofRealCLM.contDiff.comp (hkc.comp
        ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)))
    have hpos (vs : List (Space × Space)) :
        ContDiff ℝ ∞ (levelGapKernelJet
          (fun z ↦ c z • (levelGapDifferenceKernel r p ((a, z.1), z.2) : ℂ)) vs) := by
      induction vs with
      | nil => exact h₀
      | cons v vs ih => exact (ih.fderiv_right (by simp)).clm_apply contDiff_const
    exact hpos vs
  let A := (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + vs.length + 3)) * H ^ m
  have hA : 0 ≤ A := by
    unfold A compactFourierDecayConstant
    positivity
  have hn := norm_levelGapDifferenceKernelJet_mul_le hS hH hH₁ hr hB hp
    (integrable_physicalLevelWeyl_slice hp.continuous hps) hEven hS₀ hc vs hd hjet
  obtain ⟨he, hF, hN⟩ := offDiagonal_kernel_fourier_bound hA
    (k := fun x y ↦ k (x, y)) hjc.continuous.measurable hn hu hu₁ hu₂
  refine ⟨he, hF, hN.trans_eq ?_⟩
  dsimp only [A]
  ring

/-- A fixed-frequency time derivative of the difference kernel is the
difference kernel of the actual time derivative of its symbol. -/
theorem levelMidpointTimeDerivative_levelGapDifferenceKernel {r : ℝ} {p : KS → ℝ}
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0) :
    levelMidpointTimeDerivative (levelGapDifferenceKernel r p) =
      levelGapDifferenceKernel r (levelMidpointTimeDerivative p) := by
  funext q
  rcases q with ⟨⟨a, x⟩, y⟩
  exact ((hasDerivAt_physicalLevelWeylKernel_time (χ := levelMidpointDiagonal r)
    hp (hs a) x y).sub
      (hasDerivAt_physicalLevelWeylKernel_time (χ := fun _ ↦ 1) hp (hs a) x y)).deriv

/-- Time differentiation at fixed frequency preserves evenness of the
metric complement and its time jets. -/
theorem levelMidpointTimeDerivative_even {p : KS → ℝ}
    (hp : ∀ z, Function.Even (fun ξ ↦ p (z, ξ))) (z : ST) :
    Function.Even (fun ξ ↦ levelMidpointTimeDerivative p (z, ξ)) := by
  intro ξ
  unfold levelMidpointTimeDerivative
  exact congrArg (fun f : ℝ → ℝ ↦ deriv f z.1) (funext fun t ↦ hp (t, z.2) ξ)

/-- A finite family of two normalized off-diagonal amplitudes has the
annular tail cost. The exponent can be either neighboring exponent since the
bound uses only its lower bound by the base exponent. -/
theorem levelGap_scaled_amplitudes_reweight
    {S : Set Space} (hS : IsCompact S) {n d loss : ℕ} (hd : n + 5 + loss + 8 ≤ 2 * d)
    {H ρ B : ℝ} (hH : 0 < H) (hsmall : H ≤ Real.exp (-1)) (hρ : 0 < ρ) (hB : 0 ≤ B)
    {b : Bool → (Space × Space) × Space → ℂ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hc : ∀ j x y, tsupport (fun ξ ↦ b j ((x, y), ξ)) ⊆ S)
    (hjet : ∀ j k, k ≤ 2 * d → ∀ x y ξ, ‖iteratedFDeriv ℝ k (fun η ↦ b j ((x, y), η)) ξ‖ ≤ B)
    (hz : ∀ j x y, ‖x - y‖ < ρ → (fun ξ ↦ b j ((x, y), ξ)) = 0)
    {u v : Space → ℂ}
    (hu : Measurable u) (hv : Measurable v) (hu₁ : Integrable u) (hv₁ : Integrable v)
    (hu₂ : MemLp u 2 volume) (hv₂ : MemLp v 2 volume)
    {levels : Finset ℕ} (hn : levels.card = n)
    {K Δ : ℕ → ℝ} {F₀ F C θ : ℝ} (hF : F₀ ≤ F) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hcap : ∀ i ∈ levels, Δ i ≤ Real.log H⁻¹ / 32)
    {U : Space → ℂ}
    (hw : MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C H ξ •
      (japaneseBracket ξ • 𝓕 u ξ)) 2 volume)
    (hvel : MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C H ξ • 𝓕 v ξ) 2 volume)
    (hsrc : MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C H ξ • U ξ) 2 volume) :
    let k := fun j x y ↦ (H ^ (loss + 3))⁻¹ •
      𝓕⁻ (fun ξ ↦ b j ((x, y), ξ)) (H⁻¹ • (x - y))
    let E := fun x ↦ θ • ((∫ y, k false x y * u y) + (∫ y, k true x y * v y))
    Integrable E ∧ MemLp (𝓕 E) 2 volume ∧ Real.exp (-F) * norm₂ (𝓕 E) ≤
      (2 * (compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (n + 5 + loss + 3)) *
        weylMomentConstant) * H ^ 3 *
        (annularTailX levels K Δ F₀ C H (𝓕 u) (𝓕 v) + annularTailY levels K Δ F₀ C H U) := by
  intro k E
  let A := compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (n + 5 + loss + 3)
  have hA : 0 ≤ A := by
    unfold A compactFourierDecayConstant
    positivity
  have hH₁ := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hC (j : Bool) (x y : Space) :
      ContDiff ℝ (2 * d : ℕ) (fun ξ ↦ b j ((x, y), ξ)) :=
    ((hb j).comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr (le_top : ((2 * d : ℕ) : WithTop ℕ) ≤ ⊤))
  have hN (j : Bool) :=
    norm_scaled_offDiagonal_fourier_le hS hH hH₁ hρ hB hd (hC j) (hc j)
      (hjet j) (hz j)
  have hmeas (j : Bool) : Measurable (Function.uncurry (k j)) := by
    let amp : (Space × Space) × Space → ℂ := fun q ↦
      (Real.fourierChar (inner ℝ q.2 (H⁻¹ • (q.1.1 - q.1.2))) : ℂ) * b j q
    have hph : Continuous (fun q : (Space × Space) × Space ↦
        inner ℝ q.2 (H⁻¹ • (q.1.1 - q.1.2))) :=
      continuous_snd.inner ((continuous_const_smul H⁻¹).comp
        (continuous_fst.fst.sub continuous_fst.snd))
    have ha : Continuous amp :=
      ((continuous_subtypeVal.comp Real.continuous_fourierChar).comp hph).mul (hb j).continuous
    change Measurable (fun q : Space × Space ↦ (H ^ (loss + 3))⁻¹ •
      𝓕⁻ (fun ξ ↦ b j (q, ξ)) (H⁻¹ • (q.1 - q.2)))
    simp only [Real.fourierInv_eq]
    exact (measurable_const (a := (H ^ (loss + 3))⁻¹)).smul
      ha.measurable.stronglyMeasurable.integral_prod_right.measurable
  exact levelGap_kernel_pair_reweight hA hH hsmall (hmeas false) (hmeas true)
    (hN false) (hN true) hu hv hu₁ hv₁ hu₂ hv₂ hn hF hθ hcap hw hvel hsrc

/-- Differentiating the output position at fixed time commutes with kernel
action on a compact test. -/
theorem fderiv_physicalLevelKernelTest_space {k : KS → ℝ} {w : ST → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x v : Space) :
    fderiv ℝ (fun x ↦ physicalLevelKernelTest k w (a, x)) x v =
      ∫ y, fderiv ℝ (fun x ↦ k ((a, x), y)) x v * w (a, y) := by
  let F : Set Space := Prod.snd '' tsupport w
  have hF : IsCompact F := hwc.image continuous_snd
  let f (x y : Space) := k ((a, x), y) * w (a, y)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (hk.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).mul
      (hw.comp (contDiff_const.prodMk contDiff_snd))
  have hz (y : Space) (hy : y ∉ F) : w (a, y) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hy ⟨(a, y), h, rfl⟩)
  have hFull : (fun x ↦ ∫ y in F, f x y) = fun x ↦ physicalLevelKernelTest k w (a, x) :=
    funext fun x ↦ setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ mul_eq_zero_of_right _ (hz y hy))
  have h := hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := f) (x₀ := x)
    univ_mem hF hF.measure_ne_top Subset.rfl
    (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn
  have hf' : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ (fun x ↦ f x y) x) :=
    (hf.comp (contDiff_snd.prodMk contDiff_fst)).fderiv contDiff_const (by simp)
  have hi : IntegrableOn (fun y ↦ fderiv ℝ (fun x ↦ f x y) x) F :=
    hf'.continuous.continuousOn.integrableOn_compact hF
  rw [hFull] at h
  rw [h.fderiv, ContinuousLinearMap.integral_apply hi]
  have hd (y : Space) : fderiv ℝ (fun x ↦ f x y) x v =
      fderiv ℝ (fun x ↦ k ((a, x), y)) x v * w (a, y) := by
    have hkc : ContDiff ℝ ∞ (fun x ↦ k ((a, x), y)) :=
      hk.comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
    have hd := hkc.differentiable (by simp) x
    have h := congrArg (fun D : Space →L[ℝ] ℝ ↦ D v) (hd.hasFDerivAt.mul_const (w (a, y))).fderiv
    change _ = w (a, y) * fderiv ℝ (fun x ↦ k ((a, x), y)) x v at h
    exact h.trans (mul_comm _ _)
  simp only [hd]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy ↦ mul_eq_zero_of_right _ (hz y hy))

/-- The spatial first-order commutator with a variable coefficient is
an ordinary kernel action. It uses the output derivative and the input
divergence of the coefficient times the kernel. -/
theorem physicalLevelKernelTest_space_commutator
    {k : KS → ℝ} {w : ST → ℝ} {b : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hb : ContDiff ℝ ∞ b) (a : ℝ) (x v : Space) :
    b x * fderiv ℝ (fun x ↦ physicalLevelKernelTest k w (a, x)) x v -
      (∫ y, k ((a, x), y) * (b y * fderiv ℝ (fun y ↦ w (a, y)) y v)) =
      b x * (∫ y, fderiv ℝ (fun x ↦ k ((a, x), y)) x v * w (a, y)) +
        ∫ y, fderiv ℝ (fun y ↦ k ((a, x), y) * b y) y v * w (a, y) := by
  have hwS : ContDiff ℝ ∞ (fun y ↦ w (a, y)) :=
    hw.comp (contDiff_const.prodMk contDiff_id)
  have hwS₀ : HasCompactSupport (fun y ↦ w (a, y)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    exact fun y hy ↦ ⟨(a, y), subset_tsupport w hy, rfl⟩
  have hkS : ContDiff ℝ ∞ (fun y ↦ k ((a, x), y) * b y) :=
    (hk.comp (contDiff_const.prodMk contDiff_id)).mul hb
  simp only [fderiv_physicalLevelKernelTest_space hk hw hwc, ← mul_assoc]
  rw [integral_levelGap_mul_fderiv_eq_neg hkS hwS hwS₀, sub_neg_eq_add]

/-- The time-time part of the properly supported midpoint commutator has
a separated error at either neighboring weight. The finite seminorms here
are those of the first and second actual time jets at fixed frequency. -/
theorem levelMidpointHighCutoff_time_commutator_reweight
    {r : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ} {w : ST → ℝ}
    (hr : 0 < r) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (hsmall : H a ≤ Real.exp (-1))
    {S : Set Space} (hS : IsCompact S) {n d : ℕ} (hd : n + 13 ≤ 2 * d)
    {B : ℝ} (hB : 0 ≤ B)
    {levels : Finset ℕ} (hn : levels.card = n)
    {K Δ : ℕ → ℝ} {F₀ F C θ : ℝ} (hF : F₀ ≤ F) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hcap : ∀ i ∈ levels, Δ i ≤ Real.log (H a)⁻¹ / 32)
    {U : Space → ℂ} :
    let p := physicalLevelMetricComplement H g lo hi
    let T := levelMidpointTimeDerivative
    let pJet := fun j : Bool ↦ if j then T p else T (T p)
    let b := fun j ↦ (if j then (-2 : ℝ) else -1) • levelGapDifferenceAmplitude (H a) r a (pJet j)
    let u := fun x ↦ (w (a, x) : ℂ)
    let v := fun x ↦ (physicalLevelTimeDerivative w (a, x) : ℂ)
    (∀ j z ξ, ξ ∉ S → pJet j ((a, z), (H a)⁻¹ • ξ) = 0) →
    (∀ j k, k ≤ 2 * d → ∀ z ξ, ‖iteratedFDeriv ℝ k (fun η ↦ b j (z, η)) ξ‖ ≤ B) →
    MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C (H a) ξ •
      (japaneseBracket ξ • 𝓕 u ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C (H a) ξ • 𝓕 v ξ) 2 volume →
    MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C (H a) ξ • U ξ) 2 volume →
    let Q := levelMidpointHighCutoff r H g lo hi
    let Q₀ := fun (v : ST → ℝ) (z : ST) ↦ v z -
      physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) v z
    let dd := fun (f : ST → ℝ) (x : Space) ↦ deriv (fun b ↦ deriv (fun t ↦ f (t, x)) b) a
    let w₂ := physicalLevelTimeDerivative (physicalLevelTimeDerivative w)
    let E : Space → ℂ := fun x ↦ θ •
      Complex.ofReal ((dd (Q w) x - Q w₂ (a, x)) - (dd (Q₀ w) x - Q₀ w₂ (a, x)))
    Integrable E ∧ MemLp (𝓕 E) 2 volume ∧ Real.exp (-F) * norm₂ (𝓕 E) ≤
      (2 * (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (n + 8)) *
        weylMomentConstant) * (H a) ^ 3 *
        (annularTailX levels K Δ F₀ C (H a) (𝓕 u) (𝓕 v) + annularTailY levels K Δ F₀ C (H a) U) := by
  intro p T pJet b u v hs hjet hu hv hU Q Q₀ dd w₂ E
  have hpc := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hps (a : ℝ) := physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi a
  have hTs (a : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → T p ((b, x), ξ) = 0 := by
    obtain ⟨F, hF, hs⟩ := hps a
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support hs⟩
  have hTTs (a : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → T (T p) ((b, x), ξ) = 0 := by
    obtain ⟨F, hF, hs⟩ := hTs a
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support hs⟩
  have htc := contDiff_levelMidpointTimeDerivative hpc
  have httc := contDiff_levelMidpointTimeDerivative htc
  have hP (j : Bool) : ContDiff ℝ ∞ (pJet j) := by
    cases j <;> simpa only [pJet, Bool.false_eq_true, ite_false, ite_true]
  have hI (j : Bool) : ∀ z, Integrable (fun ξ ↦ (pJet j (z, ξ) : ℂ)) := by
    cases j
    · exact integrable_physicalLevelWeyl_slice httc.continuous hTTs
    · exact integrable_physicalLevelWeyl_slice htc.continuous hTs
  have hpe := physicalLevelMetricComplement_even H g lo hi
  have hEv (j : Bool) : ∀ z, Function.Even (fun ξ ↦ pJet j (z, ξ)) := by
    cases j
    · exact levelMidpointTimeDerivative_even (levelMidpointTimeDerivative_even hpe)
    · exact levelMidpointTimeDerivative_even hpe
  have hB₀ (j : Bool) : ContDiff ℝ ∞ (b j) := by
    have hχ : ContDiff ℝ ∞ (fun q : (Space × Space) × Space ↦
        levelMidpointDiagonal r (q.1.1 - q.1.2) - 1) :=
      ((contDiff_levelMidpointDiagonal r).comp (contDiff_fst.fst.sub contDiff_fst.snd)).sub contDiff_const
    have hq : ContDiff ℝ ∞ (fun q : (Space × Space) × Space ↦
        (pJet j ((a, (1 / 2 : ℝ) • (q.1.1 + q.1.2)), (H a)⁻¹ • q.2) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hP j).comp
        ((contDiff_const.prodMk ((contDiff_fst.fst.add contDiff_fst.snd).const_smul (1 / 2))).prodMk
          (contDiff_snd.const_smul (H a)⁻¹)))
    exact (hχ.smul hq).const_smul (if j then (-2 : ℝ) else -1)
  have hbs (j : Bool) (x y : Space) : tsupport (fun ξ ↦ b j ((x, y), ξ)) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro ξ hξ
    by_contra hξS
    exact hξ (by simp only [b, Pi.smul_apply, levelGapDifferenceAmplitude, hs _ _ _ hξS,
      Complex.ofReal_zero, smul_zero])
  have hbz (j : Bool) (x y : Space) (hxy : ‖x - y‖ < r / 2) :
      (fun ξ ↦ b j ((x, y), ξ)) = 0 := by
    funext ξ
    simp only [b, Pi.smul_apply, levelGapDifferenceAmplitude, levelMidpointDiagonal_eq_one hr hxy.le,
      sub_self, zero_smul, smul_zero, Pi.zero_apply]
  have hslices {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
      let f := fun x ↦ (w (a, x) : ℂ)
      Measurable f ∧ Integrable f ∧ MemLp f 2 volume := by
    intro f
    have hf : ContDiff ℝ ∞ f :=
      Complex.ofRealCLM.contDiff.comp (hw.comp (contDiff_const.prodMk contDiff_id))
    have hfc : HasCompactSupport f := by
      apply HasCompactSupport.of_support_subset_isCompact (hc.image continuous_snd)
      intro x hx
      refine ⟨(a, x), subset_tsupport w (fun h ↦ hx ?_), rfl⟩
      change Complex.ofReal (w (a, x)) = 0
      rw [h, Complex.ofReal_zero]
    exact ⟨hf.continuous.measurable, hf.continuous.integrable_of_hasCompactSupport hfc,
      (hfc.toSchwartzMap hf).memLp 2 (by norm_num) volume⟩
  obtain ⟨huM, hu₁, hu₂⟩ := hslices hw hwc
  have hwd := physicalLevelTimeDerivative_test hw
  obtain ⟨hvM, hv₁, hv₂⟩ := hslices hwd.1 (hwc.of_isClosed_subset (isClosed_tsupport _) hwd.2)
  have htail := levelGap_scaled_amplitudes_reweight hS (loss := 0)
    (by omega : n + 5 + 0 + 8 ≤ 2 * d) (hHp a) hsmall (half_pos hr) hB
    hB₀ hbs (fun j k hk x y ξ ↦ hjet j k hk (x, y) ξ) hbz huM hvM hu₁ hv₁ hu₂ hv₂
    hn hF hθ hcap hu hv hU
  let k := fun j x y ↦ ((if j then (-2 : ℝ) else -1) : ℝ) •
    (levelGapDifferenceKernel r (pJet j) ((a, x), y) : ℂ)
  have hk (j : Bool) (x y : Space) :
      (H a ^ (0 + 3 : ℕ))⁻¹ • 𝓕⁻ (fun ξ ↦ b j ((x, y), ξ)) ((H a)⁻¹ • (x - y)) =
        k j x y := by
    rw [show (x - y) = levelGapRelativePosition (x, y) from rfl]
    let c : ℝ := if j then -2 else -1
    change _ = c • (levelGapDifferenceKernel r (pJet j) ((a, (x, y).1), (x, y).2) : ℂ)
    rw [levelGapDifferenceKernel_eq_scaled_inverse_fourier (hHp a) (hI j) (hEv j)]
    simp only [Real.fourierInv_eq, b, Pi.smul_apply, smul_comm (Real.fourierChar _), integral_smul]
    exact smul_comm ((H a ^ 3)⁻¹) c _
  simp only [hk, Nat.add_zero, show n + 5 + 3 = n + 8 by omega] at htail
  have hTK : T (levelGapDifferenceKernel r p) = levelGapDifferenceKernel r (T p) :=
    levelMidpointTimeDerivative_levelGapDifferenceKernel hpc hps
  have hTTK : T (levelGapDifferenceKernel r (T p)) = levelGapDifferenceKernel r (T (T p)) :=
    levelMidpointTimeDerivative_levelGapDifferenceKernel htc hTs
  have heq : E = fun x ↦ θ • ((∫ y, k false x y * u y) + ∫ y, k true x y * v y) := by
    funext x
    have h := levelMidpointHighCutoff_time_commutator_sub (r := r) hH hHp hg hc hEll hlo hhi
      hw hwc a x
    change (dd (Q w) x - Q w₂ (a, x)) - (dd (Q₀ w) x - Q₀ w₂ (a, x)) = _ at h
    change θ • Complex.ofReal ((dd (Q w) x - Q w₂ (a, x)) - (dd (Q₀ w) x - Q₀ w₂ (a, x))) = _
    rw [h]
    change θ • Complex.ofReal (-(physicalLevelKernelTest (T (T (levelGapDifferenceKernel r p))) w (a, x) +
      2 * physicalLevelKernelTest (T (levelGapDifferenceKernel r p))
        (physicalLevelTimeDerivative w) (a, x))) = _
    rw [hTK, hTTK]
    have hi (j : Bool) (c : ℝ) (fj : ST → ℝ) :
        (∫ y, (c • (levelGapDifferenceKernel r (pJet j) ((a, x), y) : ℂ)) * (fj (a, y) : ℂ)) =
          c • (physicalLevelKernelTest (levelGapDifferenceKernel r (pJet j)) fj (a, x) : ℂ) := by
      simp only [Complex.real_smul, physicalLevelKernelTest, mul_assoc, integral_const_mul,
        ← Complex.ofReal_mul, integral_complex_ofReal]
    have h₁ : (∫ y, k false x y * u y) =
        (-1 : ℝ) • (physicalLevelKernelTest (levelGapDifferenceKernel r (T (T p))) w (a, x) : ℂ) :=
      hi false (-1) w
    have h₂ : (∫ y, k true x y * v y) =
        (-2 : ℝ) • (physicalLevelKernelTest (levelGapDifferenceKernel r (T p))
          (physicalLevelTimeDerivative w) (a, x) : ℂ) := hi true (-2) (physicalLevelTimeDerivative w)
    rw [h₁, h₂]
    congr 1
    push_cast
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  rw [heq]
  exact htail

/-- The physical operator is linear on smooth spacetime functions, including
the untruncated midpoint action on compact tests. -/
theorem physicalLevelOperator_sub {B : Fin 3 → ST → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (b : ℝ) {u v : ST → ℝ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    physicalLevelOperator B g V b (u - v) =
      physicalLevelOperator B g V b u - physicalLevelOperator B g V b v := by
  let e := levelPhysicalCoordinates
  let f : levelSmoothSupported (ScalarCoordinates 3) univ :=
    ⟨u ∘ e, hu.comp e.contDiff, subset_univ _⟩
  let j : levelSmoothSupported (ScalarCoordinates 3) univ :=
    ⟨v ∘ e, hv.comp e.contDiff, subset_univ _⟩
  have hb := fun i ↦ (hB i).comp e.contDiff
  have hg := fun i k ↦ (hg i k).comp e.contDiff
  have hv := hV.comp e.contDiff
  have h := congrArg
    (fun q : levelSmoothSupported (ScalarCoordinates 3) univ ↦
      (q : ScalarCoordinates 3 → ℝ) ∘ e.symm)
    (map_sub (levelCoordinateOperator hb hg hv b) f j)
  funext z
  have hz := congrFun h z
  have he : (u - v) ∘ e = u ∘ e - v ∘ e := rfl
  unfold physicalLevelOperator
  rw [show (u - v) ∘ levelPhysicalCoordinates = _ from he]
  simpa only [levelCoordinateOperator_apply, Submodule.coe_sub, Function.comp_apply, Pi.sub_apply,
    physicalLevelOperator, f, j, e] using hz

/-- Replacing the properly supported midpoint high cutoff by the free one
changes the full spatial-cutoff commutator by the negative commutator with
the difference of the two low kernels. The ramp is evaluated outside the
commutator. -/
theorem physicalLevelOperator_high_commutator_sub
    {r b θ : ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {p : KS → ℝ} {w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hk : ContDiff ℝ ∞ (physicalLevelWeylKernel (levelMidpointDiagonal r) p))
    (hl : ContDiff ℝ ∞ (physicalLevelWeylKernel (fun _ ↦ 1) p)) (z : ST) :
    let P := physicalLevelOperator B g V b
    let Q := fun χ u ↦ u - physicalLevelKernelTest (physicalLevelWeylKernel χ p) u
    let E := physicalLevelKernelTest (levelGapDifferenceKernel r p)
    θ * ((P (Q (levelMidpointDiagonal r) w) z - Q (levelMidpointDiagonal r) (P w) z) -
      (P (Q (fun _ ↦ 1) w) z - Q (fun _ ↦ 1) (P w) z)) =
      θ * (E (P w) z - P (E w) z) := by
  intro P Q E
  have hsub (f : ST → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
      Q (levelMidpointDiagonal r) f - Q (fun _ ↦ 1) f = -E f := by
    funext z
    dsimp only [Q, E, levelGapDifferenceKernel, Pi.sub_apply, Pi.neg_apply]
    rw [physicalLevelKernelTest_sub_kernel hk.continuous hl.continuous hf hfc]
    ring
  have hproper : ContDiff ℝ ∞ (Q (levelMidpointDiagonal r) w) :=
    hw.sub (contDiff_physicalLevelKernelTest hk hw hwc)
  have hfree : ContDiff ℝ ∞ (Q (fun _ ↦ 1) w) :=
    hw.sub (contDiff_physicalLevelKernelTest hl hw hwc)
  have hE : ContDiff ℝ ∞ (E w) := contDiff_physicalLevelKernelTest (hk.sub hl) hw hwc
  have hneg : P (-E w) = -P (E w) := by
    have he := physicalLevelOperator_sub hB hg hV b
      (u := (0 : ST → ℝ)) (v := E w) contDiff_const hE
    have hz : P 0 = 0 := by
      let e := levelPhysicalCoordinates
      let L := levelCoordinateOperator (S := univ) (fun i ↦ (hB i).comp e.contDiff)
        (fun i j ↦ (hg i j).comp e.contDiff) (hV.comp e.contDiff) b
      have hz₀ := congrArg (fun f : levelSmoothSupported (ScalarCoordinates 3) univ ↦
        (f : ScalarCoordinates 3 → ℝ) ∘ e.symm) (map_zero L)
      funext z
      change P (0 : ST → ℝ) z = 0
      have hz' := congrFun hz₀ z
      have he : (0 : ST → ℝ) ∘ e = (0 : ScalarCoordinates 3 → ℝ) := rfl
      change scalarShiftedOperator _ _ _ b ((0 : ST → ℝ) ∘ e) (e.symm z) = _
      rw [he]
      simpa only [L, levelCoordinateOperator_apply, Submodule.coe_zero, Function.comp_apply,
        Pi.zero_apply, physicalLevelOperator, P, e] using hz'
    change P (0 - E w) = P 0 - P (E w) at he
    rwa [hz, zero_sub, zero_sub] at he
  have hout : P (Q (levelMidpointDiagonal r) w) - P (Q (fun _ ↦ 1) w) = -P (E w) := by
    have h := physicalLevelOperator_sub hB hg hV b hproper hfree
    change P (Q (levelMidpointDiagonal r) w - Q (fun _ ↦ 1) w) = _ at h
    rw [hsub w hw.continuous hwc, hneg] at h
    exact h.symm
  have houtz := congrFun hout z
  have hpw := physicalLevelOperator_test hB hg hV b hw
  have hpwc : HasCompactSupport (P w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hpw.2
  have hinz := congrFun (hsub (P w) hpw.1.continuous hpwc) z
  simp only [Pi.sub_apply, Pi.neg_apply] at houtz hinz
  congr 1
  linarith only [houtz, hinz]

private theorem gapKernel_space_slice_deriv {k : KS → ℝ}
    (hk : ContDiff ℝ ∞ k) (a : ℝ) (x y v : Space) :
    fderiv ℝ (fun x ↦ k ((a, x), y)) x v = fderiv ℝ k ((a, x), y) ((0, v), 0) := by
  have h : HasFDerivAt (fun x : Space ↦ ((a, x), y))
      (((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)).prod 0) x :=
    ((hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)).prodMk (hasFDerivAt_const y x)
  exact congrArg (fun D : Space →L[ℝ] ℝ ↦ D v)
    (((hk.differentiable (by simp) ((a, x), y)).hasFDerivAt.comp x h).fderiv)

/-- A spatial second-order term with variable coefficient has a commutator
kernel containing two output derivatives and the adjoint input derivative.
This applies separately to every second-order spatial term in a differential
operator written with its coefficients on the left. -/
theorem physicalLevelKernelTest_space_second_commutator
    {k : KS → ℝ} {w : ST → ℝ} {b : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hb : ContDiff ℝ ∞ b) (a : ℝ) (x u v : Space) :
    let e := fun z ↦ physicalLevelKernelTest k w (a, z)
    let W := fun y ↦ w (a, y)
    let d := fun (f : Space → ℝ) (u : Space) y ↦ fderiv ℝ f y u
    let ky := fun y ↦ k ((a, x), y) * b y
    b x * d (d e v) u x - (∫ y, k ((a, x), y) * (b y * d (d W v) u y)) =
      b x * (∫ y, d (d (fun x ↦ k ((a, x), y)) v) u x * W y) -
        ∫ y, d (d ky u) v y * W y := by
  intro e W d ky
  have hwS : ContDiff ℝ ∞ W := hw.comp (contDiff_const.prodMk contDiff_id)
  have hwS₀ : HasCompactSupport W := by
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    exact fun y hy ↦ ⟨(a, y), subset_tsupport w hy, rfl⟩
  have hkS : ContDiff ℝ ∞ ky := (hk.comp (contDiff_const.prodMk contDiff_id)).mul hb
  let kv : KS → ℝ := fun q ↦ fderiv ℝ k q ((0, v), 0)
  have hkv : ContDiff ℝ ∞ kv := (hk.fderiv_right (by simp)).clm_apply contDiff_const
  have he : d e v = fun x ↦ physicalLevelKernelTest kv w (a, x) := by
    funext x
    change fderiv ℝ (fun x ↦ physicalLevelKernelTest k w (a, x)) x v = _
    rw [fderiv_physicalLevelKernelTest_space hk hw hwc]
    simp only [gapKernel_space_slice_deriv hk, physicalLevelKernelTest, kv]
  have hkv_eq (y : Space) : (fun x ↦ kv ((a, x), y)) = d (fun x ↦ k ((a, x), y)) v :=
    funext fun x ↦ (gapKernel_space_slice_deriv hk a x y v).symm
  rw [he]
  simp only [← mul_assoc]
  change b x * fderiv ℝ (fun x ↦ physicalLevelKernelTest kv w (a, x)) x u -
    (∫ y, ky y * fderiv ℝ (fun z ↦ fderiv ℝ W z v) y u) = _
  rw [fderiv_physicalLevelKernelTest_space hkv hw hwc,
    integral_levelGap_mul_fderiv_fderiv_eq hkS hwS hwS₀]
  simp only [hkv_eq, W, d]

/-- The mixed space-time commutator contains the spatial output derivative
of the time-differentiated kernel acting on the test, and a first-order
spatial commutator kernel acting on the time derivative of the test. -/
theorem physicalLevelKernelTest_mixed_commutator
    {k : KS → ℝ} {w : ST → ℝ} {b : Space → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hb : ContDiff ℝ ∞ b) (a : ℝ) (x v : Space) :
    let kt := levelMidpointTimeDerivative k
    let wt := physicalLevelTimeDerivative w
    let e := fun x ↦ deriv (fun t ↦ physicalLevelKernelTest k w (t, x)) a
    b x * fderiv ℝ e x v -
      (∫ y, k ((a, x), y) * (b y * fderiv ℝ (fun y ↦ wt (a, y)) y v)) =
      b x * (∫ y, fderiv ℝ (fun x ↦ kt ((a, x), y)) x v * w (a, y)) +
        (b x * (∫ y, fderiv ℝ (fun x ↦ k ((a, x), y)) x v * wt (a, y)) +
          ∫ y, fderiv ℝ (fun y ↦ k ((a, x), y) * b y) y v * wt (a, y)) := by
  intro kt wt e
  have hkt : ContDiff ℝ ∞ kt := contDiff_levelMidpointTimeDerivative hk
  have hwt := physicalLevelTimeDerivative_test hw
  have hwtc : HasCompactSupport wt := hwc.of_isClosed_subset (isClosed_tsupport _) hwt.2
  let et := fun x ↦ physicalLevelKernelTest kt w (a, x)
  let ew := fun x ↦ physicalLevelKernelTest k wt (a, x)
  have he : e = et + ew := funext fun x ↦
    (hasDerivAt_physicalLevelKernelTest_time hk hw hwc a x).deriv
  have het : ContDiff ℝ ∞ et :=
    (contDiff_physicalLevelKernelTest hkt hw hwc).comp (contDiff_const.prodMk contDiff_id)
  have hew : ContDiff ℝ ∞ ew :=
    (contDiff_physicalLevelKernelTest hk hwt.1 hwtc).comp (contDiff_const.prodMk contDiff_id)
  have hde : fderiv ℝ e x v = fderiv ℝ et x v + fderiv ℝ ew x v := by
    rw [he, fderiv_add (het.differentiable (by simp) x) (hew.differentiable (by simp) x)]
    rfl
  have hdet : fderiv ℝ et x v = _ := fderiv_physicalLevelKernelTest_space hkt hw hwc a x v
  have hmix := physicalLevelKernelTest_space_commutator hk hwt.1 hwtc hb a x v
  change b x * fderiv ℝ ew x v - _ = _ at hmix
  rw [hde, mul_add, add_sub_assoc, hmix, hdet]

/-- Multiplication by a potential commutes up to the difference of its
values at the two positions of the kernel. -/
theorem physicalLevelKernelTest_potential_commutator
    {k : KS → ℝ} {w : ST → ℝ} {V : ST → ℝ}
    (hk : Continuous k) (hw : Continuous w) (hwc : HasCompactSupport w)
    (hV : Continuous V) (z : ST) :
    V z * physicalLevelKernelTest k w z - physicalLevelKernelTest k (V * w) z =
      ∫ y, (V z - V (z.1, y)) * k (z, y) * w (z.1, y) := by
  have h₁ := (kernel_mul_slice_integrable hk hw hwc z).const_mul (V z)
  have h₂ := kernel_mul_slice_integrable hk (hV.mul hw) hwc.mul_left z
  simp only [physicalLevelKernelTest]
  rw [← integral_const_mul, ← integral_sub h₁ h₂]
  apply integral_congr_ae
  exact .of_forall fun y ↦ by
    simp only [Pi.mul_apply]
    ring

/-- A time derivative with a variable coefficient contributes the kernel
time jet and the difference of coefficient values acting on the input time
derivative. -/
theorem physicalLevelKernelTest_time_commutator
    {k : KS → ℝ} {w : ST → ℝ} {b : ST → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hb : Continuous b) (a : ℝ) (x : Space) :
    let wt := physicalLevelTimeDerivative w
    b (a, x) * deriv (fun t ↦ physicalLevelKernelTest k w (t, x)) a -
      physicalLevelKernelTest k (b * wt) (a, x) =
      b (a, x) * physicalLevelKernelTest (levelMidpointTimeDerivative k) w (a, x) +
        ∫ y, (b (a, x) - b (a, y)) * k ((a, x), y) * wt (a, y) := by
  intro wt
  have hwt := physicalLevelTimeDerivative_test hw
  have hwtc : HasCompactSupport wt := hwc.of_isClosed_subset (isClosed_tsupport _) hwt.2
  rw [(hasDerivAt_physicalLevelKernelTest_time hk hw hwc a x).deriv, mul_add, add_sub_assoc]
  exact congrArg (fun t ↦ b (a, x) *
    physicalLevelKernelTest (levelMidpointTimeDerivative k) w (a, x) + t)
    (physicalLevelKernelTest_potential_commutator hk.continuous hwt.1.continuous hwtc hb (a, x))

private theorem gapDirectional_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun x ↦ fderiv ℝ f x v) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem gapDirectional_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun x ↦ f x * g x) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change HasFDerivAt (fun x ↦ f x * g x) _ x at h
  rw [h.fderiv]
  change f x * fderiv ℝ g x v + g x * fderiv ℝ f x v = _
  ring

private theorem gapDirectional_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {f : ι → E → ℝ} {x : E} (hf : ∀ i, DifferentiableAt ℝ (f i) x) (v : E) :
    fderiv ℝ (fun x ↦ ∑ i, f i x) x v = ∑ i, fderiv ℝ (f i) x v := by
  rw [fderiv_fun_sum (fun i _ ↦ hf i)]
  simp only [sum_apply]

private theorem gapDirectional_commute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : E) :
    fderiv ℝ (fun x ↦ fderiv ℝ f x v) x w =
      fderiv ℝ (fun x ↦ fderiv ℝ f x w) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const (c := v)),
    fderiv_clm_apply hd (differentiableAt_const (c := w))]
  have hzero (v : E) : fderiv ℝ (fun _ : E ↦ v) x = 0 := (hasFDerivAt_const v x).fderiv
  rw [hzero, hzero]
  have hcomp : fderiv ℝ f x ∘L (0 : E →L[ℝ] E) = 0 := by ext z; simp
  simp only [hcomp, zero_add]
  change fderiv ℝ (fderiv ℝ f) x w v = fderiv ℝ (fderiv ℝ f) x v w
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w v

/-- The physical scalar operator in Cartesian differential form. The
coefficients of its time-time, mixed, spatial, and multiplication terms are
explicit, so each spatial derivative can be transferred on a fixed slice. -/
theorem scalarShiftedOperator_differential_expansion
    {B : Fin 3 → ScalarCoordinates 3 → ℝ}
    {g : Fin 3 → Fin 3 → ScalarCoordinates 3 → ℝ} {V w : ScalarCoordinates 3 → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hw : ContDiff ℝ ∞ w) (b : ℝ) (x : ScalarCoordinates 3) :
    let dt := fun (f : ScalarCoordinates 3 → ℝ) z ↦ fderiv ℝ f z (1, 0)
    let d := fun i (f : ScalarCoordinates 3 → ℝ) z ↦ fderiv ℝ f z (scalarSpatialDirection i)
    let c := fun z ↦ (∑ i, d i (B i) z) / 2 + b
    scalarShiftedOperator B g V b w x =
      dt (dt w) x + (∑ i, 2 * B i x * d i (dt w) x) + (2 * c x) * dt w x +
        (∑ i, ∑ j, (B i x * B j x - g i j x) * d i (d j w) x) +
        (∑ i, (dt (B i) x + (∑ j, B j x * d j (B i) x) +
          2 * c x * B i x - ∑ j, d j (g j i) x) * d i w x) +
        (dt c x + (∑ i, B i x * d i c x) + (c x) ^ 2 + V x) * w x := by
  intro dt d c
  let A (u : ScalarCoordinates 3 → ℝ) := scalarTransport B u + b • u
  let N (u : ScalarCoordinates 3 → ℝ) := fun z ↦
    (dt u z + ∑ i, B i z * d i u z) + c z * u z
  have hA (u : ScalarCoordinates 3 → ℝ) (hu : ContDiff ℝ ∞ u) : A u = N u := by
    funext z
    change scalarTransport B u z + b * u z = _
    rw [scalarTransport_apply (fun i ↦ (hB i).differentiable (by simp) z)
      (hu.differentiable (by simp) z)]
    change dt u z + (∑ i, B i z * d i u z) + ((∑ i, d i (B i) z) / 2) * u z + b * u z =
      dt u z + (∑ i, B i z * d i u z) + c z * u z
    dsimp only [c]
    ring
  have hc : ContDiff ℝ ∞ c :=
    ((ContDiff.sum fun i _ ↦ gapDirectional_contDiff (hB i) _).div_const 2).add contDiff_const
  have hN : ContDiff ℝ ∞ (N w) :=
    ((gapDirectional_contDiff hw _).add
      (ContDiff.sum fun i _ ↦ (hB i).mul (gapDirectional_contDiff hw _))).add (hc.mul hw)
  have hdN (v : ScalarCoordinates 3) : fderiv ℝ (N w) x v =
      fderiv ℝ (dt w) x v +
        (∑ i, (fderiv ℝ (B i) x v * d i w x + B i x * fderiv ℝ (d i w) x v)) +
        (fderiv ℝ c x v * w x + c x * fderiv ℝ w x v) := by
    have h1 : DifferentiableAt ℝ (dt w) x :=
      (gapDirectional_contDiff hw _).differentiable (by simp) x
    have h2 (i : Fin 3) : DifferentiableAt ℝ (fun z ↦ B i z * d i w z) x :=
      ((hB i).mul (gapDirectional_contDiff hw _)).differentiable (by simp) x
    have h3 : DifferentiableAt ℝ (fun z ↦ c z * w z) x :=
      (hc.mul hw).differentiable (by simp) x
    have h2s : DifferentiableAt ℝ (fun z ↦ ∑ i, B i z * d i w z) x :=
      (ContDiff.sum (fun i _ ↦ (hB i).mul (gapDirectional_contDiff hw _))).differentiable (by simp) x
    change fderiv ℝ ((dt w + (fun z ↦ ∑ i, B i z * d i w z)) +
      (fun z ↦ c z * w z)) x v = _
    rw [fderiv_add (h1.add h2s) h3, fderiv_add h1 h2s]
    simp only [add_apply, gapDirectional_sum h2,
      gapDirectional_mul (hc.differentiable (by simp) x) (hw.differentiable (by simp) x)]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    exact gapDirectional_mul ((hB i).differentiable (by simp) x)
      ((gapDirectional_contDiff hw _).differentiable (by simp) x) _
  have hM : scalarDivergenceOperator g w x =
      -(∑ i, ∑ j, (d i (g i j) x * d j w x + g i j x * d i (d j w) x)) := by
    have hf (i j : Fin 3) : DifferentiableAt ℝ (fun z ↦ g i j z * d j w z) x :=
      ((hg i j).mul (gapDirectional_contDiff hw _)).differentiable (by simp) x
    unfold scalarDivergenceOperator
    simp only [Pi.neg_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change fderiv ℝ (fun y ↦ ∑ j, g i j y * (fderiv ℝ w y (scalarSpatialDirection j))) x
      (scalarSpatialDirection i) = _
    rw [gapDirectional_sum (hf i)]
    apply Finset.sum_congr rfl
    intro j _
    exact gapDirectional_mul ((hg i j).differentiable (by simp) x)
      ((gapDirectional_contDiff hw _).differentiable (by simp) x) _
  have hswap (i : Fin 3) : dt (d i w) x = d i (dt w) x :=
    gapDirectional_commute hw x (scalarSpatialDirection i) (1, 0)
  change A (A w) x + scalarDivergenceOperator g w x + V x * w x = _
  rw [hA w hw, hA (N w) hN, hM]
  have hdt : dt (N w) x = dt (dt w) x +
      (∑ i, (dt (B i) x * d i w x + B i x * d i (dt w) x)) +
      (dt c x * w x + c x * dt w x) := by
    have h := hdN (1, 0)
    change dt (N w) x = dt (dt w) x +
      (∑ i, (dt (B i) x * d i w x + B i x * dt (d i w) x)) +
      (dt c x * w x + c x * dt w x) at h
    simpa only [hswap] using h
  have hds (i : Fin 3) : d i (N w) x = d i (dt w) x +
      (∑ j, (d i (B j) x * d j w x + B j x * d i (d j w) x)) +
      (d i c x * w x + c x * d i w x) := hdN _
  simp only [N, hdt, hds, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, add_mul, mul_add, sub_mul]
  rw [Finset.sum_comm (f := fun i j ↦ B i x * (d i (B j) x * d j w x)),
    Finset.sum_comm (f := fun i j ↦ d i (g i j) x * d j w x)]
  ring_nf
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- The spatial coordinate directions in the Euclidean carrier of the
midpoint integral. -/
@[expose] def levelGapSpatialDirection (i : Fin 3) : Space :=
  (levelPhysicalCoordinates (scalarSpatialDirection i)).2

private theorem gapDerivative_comp_coordinates {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : ScalarCoordinates 3) :
    (fun z ↦ fderiv ℝ (f ∘ levelPhysicalCoordinates) z v) =
      (fun z ↦ fderiv ℝ f z (levelPhysicalCoordinates v)) ∘ levelPhysicalCoordinates := by
  funext z
  exact congrArg (fun D : ScalarCoordinates 3 →L[ℝ] ℝ ↦ D v)
    (((hf.differentiable (by simp) (levelPhysicalCoordinates z)).hasFDerivAt.comp z
      levelPhysicalCoordinates.toContinuousLinearMap.hasFDerivAt).fderiv)

private theorem gapDerivative_comp_time {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) :
    (fun z ↦ fderiv ℝ (f ∘ levelPhysicalCoordinates) z (1, 0)) =
      physicalLevelTimeDerivative f ∘ levelPhysicalCoordinates := by
  rw [gapDerivative_comp_coordinates hf]
  have h : levelPhysicalCoordinates (1, 0) = (1, 0) := by
    unfold levelPhysicalCoordinates
    simp
  rw [h]
  rfl

private theorem gapDerivative_comp_space {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    (fun z ↦ fderiv ℝ (f ∘ levelPhysicalCoordinates) z (scalarSpatialDirection i)) =
      (fun z ↦ fderiv ℝ f z (0, levelGapSpatialDirection i)) ∘ levelPhysicalCoordinates := by
  rw [gapDerivative_comp_coordinates hf]
  have h : levelPhysicalCoordinates (scalarSpatialDirection i) = (0, levelGapSpatialDirection i) := by
    apply Prod.ext
    · unfold levelPhysicalCoordinates scalarSpatialDirection
      rfl
    · rfl
  rw [h]

/-- The Cartesian differential expansion in the same coordinates as the
physical midpoint cutoff, with the time-time coefficient equal to one. -/
theorem physicalLevelOperator_differential_expansion
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hw : ContDiff ℝ ∞ w) (b : ℝ) (x : ST) :
    let dt := physicalLevelTimeDerivative
    let d := fun i (f : ST → ℝ) z ↦ fderiv ℝ f z (0, levelGapSpatialDirection i)
    let c := fun z ↦ (∑ i, d i (B i) z) / 2 + b
    physicalLevelOperator B g V b w x =
      dt (dt w) x + (∑ i, 2 * B i x * d i (dt w) x) + (2 * c x) * dt w x +
        (∑ i, ∑ j, (B i x * B j x - g i j x) * d i (d j w) x) +
        (∑ i, (dt (B i) x + (∑ j, B j x * d j (B i) x) +
          2 * c x * B i x - ∑ j, d j (g j i) x) * d i w x) +
        (dt c x + (∑ i, B i x * d i c x) + (c x) ^ 2 + V x) * w x := by
  intro dt d c
  let e := levelPhysicalCoordinates
  have hc : ContDiff ℝ ∞ c :=
    ((ContDiff.sum fun i _ ↦ gapDirectional_contDiff (hB i) _).div_const 2).add contDiff_const
  let dc := fun i (f : ScalarCoordinates 3 → ℝ) z ↦ fderiv ℝ f z (scalarSpatialDirection i)
  let tc := fun (f : ScalarCoordinates 3 → ℝ) z ↦ fderiv ℝ f z (1, 0)
  have hs {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
      dc i (f ∘ e) = d i f ∘ e := gapDerivative_comp_space hf i
  have ht {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) :
      tc (f ∘ e) = dt f ∘ e := gapDerivative_comp_time hf
  let cC := fun z ↦ (∑ i, dc i (B i ∘ e) z) / 2 + b
  have hcc : cC = c ∘ e := by
    funext z
    have hBs (i : Fin 3) := hs (hB i) i
    simp only [cC, hBs, Function.comp_apply, c]
  have h := scalarShiftedOperator_differential_expansion (V := V ∘ e)
    (fun i ↦ (hB i).comp e.contDiff) (fun i j ↦ (hg i j).comp e.contDiff) (hw.comp e.contDiff)
    b (e.symm x)
  let y := e.symm x
  change _ =
    tc (tc (w ∘ e)) y + (∑ i, 2 * (B i ∘ e) y * dc i (tc (w ∘ e)) y) +
      (2 * cC y) * tc (w ∘ e) y +
      (∑ i, ∑ j, ((B i ∘ e) y * (B j ∘ e) y - (g i j ∘ e) y) * dc i (dc j (w ∘ e)) y) +
      (∑ i, (tc (B i ∘ e) y + (∑ j, (B j ∘ e) y * dc j (B i ∘ e) y) +
        2 * cC y * (B i ∘ e) y - ∑ j, dc j (g j i ∘ e) y) * dc i (w ∘ e) y) +
      (tc cC y + (∑ i, (B i ∘ e) y * dc i cC y) + (cC y) ^ 2 + (V ∘ e) y) * (w ∘ e) y at h
  have htw : ContDiff ℝ ∞ (dt w) := gapDirectional_contDiff hw _
  have hdw (i : Fin 3) : ContDiff ℝ ∞ (d i w) := gapDirectional_contDiff hw _
  have hBtime (i : Fin 3) := ht (hB i)
  have hBspace (i j : Fin 3) := hs (hB i) j
  have hgspace (i j k : Fin 3) := hs (hg i j) k
  have hdwspace (i j : Fin 3) := hs (hdw i) j
  simp only [ht hw, ht htw, hs htw, hs hw, hdwspace, hBtime, hBspace, hgspace, hcc, ht hc,
    hs hc, Function.comp_apply, y, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

private theorem gapTimeDerivative_eq_deriv {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (x : Space) :
    physicalLevelTimeDerivative f (a, x) = deriv (fun t ↦ f (t, x)) a :=
  (hasDerivAt_gapTimeSlice hf a x).deriv.symm

/-- The kernel commutator with two physical time derivatives contains the
second kernel derivative on the test and its first derivative on the test
time derivative. -/
theorem physicalLevelKernelTest_time_second_commutator
    {k : KS → ℝ} {w : ST → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    let dt := physicalLevelTimeDerivative
    let T := levelMidpointTimeDerivative
    dt (dt (physicalLevelKernelTest k w)) (a, x) -
      physicalLevelKernelTest k (dt (dt w)) (a, x) =
        physicalLevelKernelTest (T (T k)) w (a, x) + 2 * physicalLevelKernelTest (T k) (dt w) (a, x) := by
  intro dt T
  have hs := contDiff_physicalLevelKernelTest hk hw hwc
  have hdd : dt (dt (physicalLevelKernelTest k w)) (a, x) =
      deriv (fun t ↦ dt (physicalLevelKernelTest k w) (t, x)) a :=
    gapTimeDerivative_eq_deriv (physicalLevelTimeDerivative_test hs).1 a x
  rw [hdd]
  have he : (fun t ↦ dt (physicalLevelKernelTest k w) (t, x)) =
      fun t ↦ deriv (fun s ↦ physicalLevelKernelTest k w (s, x)) t :=
    funext fun t ↦ gapTimeDerivative_eq_deriv hs t x
  rw [he, (hasDerivAt_deriv_physicalLevelKernelTest_time hk hw hwc a x).deriv]
  ring

private theorem gapSpatialDerivative_eq_slice {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (a : ℝ) (x v : Space) :
    fderiv ℝ f (a, x) (0, v) = fderiv ℝ (fun x ↦ f (a, x)) x v := by
  have hd : HasFDerivAt (fun x : Space ↦ (a, x))
      ((0 : Space →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Space)) x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  exact (congrArg (fun D : Space →L[ℝ] ℝ ↦ D v)
    (((hf.differentiable (by simp) (a, x)).hasFDerivAt.comp x hd).fderiv)).symm

private def gapKernelLinear {S : Set ST} (hS : IsCompact S)
    {k : KS → ℝ} (hk : Continuous k) (z : ST) : levelSmoothSupported ST S →ₗ[ℝ] ℝ where
  toFun f := physicalLevelKernelTest k f z
  map_add' f g := by
    have hf := kernel_mul_slice_integrable hk f.property.1.continuous
      (hS.of_isClosed_subset (isClosed_tsupport _) f.property.2) z
    have hg := kernel_mul_slice_integrable hk g.property.1.continuous
      (hS.of_isClosed_subset (isClosed_tsupport _) g.property.2) z
    simp only [physicalLevelKernelTest, Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add hf hg
  map_smul' c f := by
    simp only [physicalLevelKernelTest, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, ← mul_assoc]
    simp_rw [mul_comm (k (z, _)) c, mul_assoc, integral_const_mul]

/-- A normal form for the commutator with a fixed-time real kernel. Each
differential term is paired with the corresponding term acting on the
input, allowing separate input integration by parts for each coefficient. -/
theorem physicalLevelOperator_kernel_commutator_expand
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ} {k : KS → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hk : ContDiff ℝ ∞ k) (b : ℝ) (a : ℝ) (x : Space) :
    let K := physicalLevelKernelTest k
    let P := physicalLevelOperator B g V b
    let dt := physicalLevelTimeDerivative
    let T := levelMidpointTimeDerivative
    let d := fun i (f : ST → ℝ) z ↦ fderiv ℝ f z (0, levelGapSpatialDirection i)
    let c := fun z ↦ (∑ i, d i (B i) z) / 2 + b
    let β := fun i (z : ST) ↦ 2 * B i z
    let γ := fun z ↦ 2 * c z
    let m := fun i j z ↦ B i z * B j z - g i j z
    let ℓ := fun i z ↦ dt (B i) z + (∑ j, B j z * d j (B i) z) + 2 * c z * B i z -
      ∑ j, d j (g j i) z
    let W := fun z ↦ dt c z + (∑ i, B i z * d i c z) + (c z) ^ 2 + V z
    let z := (a, x)
    P (K w) z - K (P w) z =
      (physicalLevelKernelTest (T (T k)) w z + 2 * physicalLevelKernelTest (T k) (dt w) z) +
      (∑ i, (β i z * d i (dt (K w)) z - K (β i * d i (dt w)) z)) +
      (γ z * dt (K w) z - K (γ * dt w) z) +
      (∑ i, ∑ j, (m i j z * d i (d j (K w)) z - K (m i j * d i (d j w)) z)) +
      (∑ i, (ℓ i z * d i (K w) z - K (ℓ i * d i w) z)) +
      (W z * K w z - K (W * w) z) := by
  intro K P dt T d c β γ m ℓ W z
  let S := tsupport w
  let f : levelSmoothSupported ST S := ⟨w, hw, Subset.rfl⟩
  let D i := levelDirectional (S := S) (0, levelGapSpatialDirection i)
  let Dt := levelDirectional (S := S) (1, 0)
  have hc : ContDiff ℝ ∞ c :=
    ((ContDiff.sum fun i _ ↦ gapDirectional_contDiff (hB i) _).div_const 2).add contDiff_const
  have hβ (i : Fin 3) : ContDiff ℝ ∞ (β i) := contDiff_const.mul (hB i)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.mul hc
  have hm (i j : Fin 3) : ContDiff ℝ ∞ (m i j) := ((hB i).mul (hB j)).sub (hg i j)
  have hℓ (i : Fin 3) : ContDiff ℝ ∞ (ℓ i) :=
    (((gapDirectional_contDiff (hB i) _).add (ContDiff.sum fun j _ ↦
      (hB j).mul (gapDirectional_contDiff (hB i) _))).add
        ((contDiff_const.mul hc).mul (hB i))).sub
          (ContDiff.sum fun j _ ↦ gapDirectional_contDiff (hg j i) _)
  have hW : ContDiff ℝ ∞ W :=
    (((gapDirectional_contDiff hc _).add (ContDiff.sum fun i _ ↦
      (hB i).mul (gapDirectional_contDiff hc _))).add (hc.pow 2)).add hV
  let out := Dt (Dt f) + (∑ i, levelMultiply (hβ i) (D i (Dt f))) +
    levelMultiply hγ (Dt f) + (∑ i, ∑ j, levelMultiply (hm i j) (D i (D j f))) +
    (∑ i, levelMultiply (hℓ i) (D i f)) + levelMultiply hW f
  have hOut : (out : ST → ℝ) = P w := by
    funext z
    change (out : ST → ℝ) z = physicalLevelOperator B g V b w z
    rw [physicalLevelOperator_differential_expansion hB hg hw]
    simp only [out, D, Dt, levelDirectional, levelMultiply, Submodule.coe_add, Submodule.coe_sum,
      Finset.sum_apply, Pi.add_apply, smul_eq_mul, f, β, γ, m, ℓ, W, c, d, dt,
      physicalLevelTimeDerivative]
    rfl
  let J := gapKernelLinear (S := S) hwc hk.continuous z
  have hin : K (P w) z = K (dt (dt w)) z +
      (∑ i, K (β i * d i (dt w)) z) + K (γ * dt w) z +
      (∑ i, ∑ j, K (m i j * d i (d j w)) z) +
      (∑ i, K (ℓ i * d i w) z) + K (W * w) z := by
    rw [← hOut]
    change J out = _
    simp only [out, map_add, map_sum]
    rfl
  have hKw := contDiff_physicalLevelKernelTest hk hw hwc
  have hout := physicalLevelOperator_differential_expansion (V := V) hB hg hKw b z
  change P (K w) z = _ at hout
  rw [hout, hin]
  simp only [Finset.sum_sub_distrib, β, γ, m, ℓ, W, c, d, dt]
  have htime := physicalLevelKernelTest_time_second_commutator hk hw hwc a x
  change dt (dt (K w)) z - K (dt (dt w)) z = _ at htime
  linarith only [htime]

/-- The full commutator after spatial integration by parts. Every integral
contains only the test or its first time derivative. The differentiated
coefficients inside input derivatives are part of the kernel. -/
theorem physicalLevelOperator_kernel_commutator_integrals
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ} {k : KS → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hk : ContDiff ℝ ∞ k) (b : ℝ) (a : ℝ) (x : Space) :
    let K := physicalLevelKernelTest k
    let P := physicalLevelOperator B g V b
    let dt := physicalLevelTimeDerivative
    let T := levelMidpointTimeDerivative
    let v := levelGapSpatialDirection
    let d := fun i (f : ST → ℝ) z ↦ fderiv ℝ f z (0, v i)
    let c := fun z ↦ (∑ i, d i (B i) z) / 2 + b
    let β := fun i (z : ST) ↦ 2 * B i z
    let γ := fun z ↦ 2 * c z
    let m := fun i j z ↦ B i z * B j z - g i j z
    let ℓ := fun i z ↦ dt (B i) z + (∑ j, B j z * d j (B i) z) + 2 * c z * B i z -
      ∑ j, d j (g j i) z
    let W := fun z ↦ dt c z + (∑ i, B i z * d i c z) + (c z) ^ 2 + V z
    let z := (a, x)
    let dx := fun i (q : Space → ℝ) x ↦ fderiv ℝ q x (v i)
    P (K w) z - K (P w) z =
      physicalLevelKernelTest (T (T k)) w z + 2 * physicalLevelKernelTest (T k) (dt w) z +
      (∑ i, (β i z * (∫ y, dx i (fun x ↦ T k ((a, x), y)) x * w (a, y)) +
        (β i z * (∫ y, dx i (fun x ↦ k ((a, x), y)) x * dt w (a, y)) +
          ∫ y, dx i (fun y ↦ k (z, y) * β i (a, y)) y * dt w (a, y)))) +
      (γ z * physicalLevelKernelTest (T k) w z +
        ∫ y, (γ z - γ (a, y)) * k (z, y) * dt w (a, y)) +
      (∑ i, ∑ j, (m i j z * (∫ y, dx i (dx j (fun x ↦ k ((a, x), y))) x * w (a, y)) -
        ∫ y, dx j (dx i (fun y ↦ k (z, y) * m i j (a, y))) y * w (a, y))) +
      (∑ i, (ℓ i z * (∫ y, dx i (fun x ↦ k ((a, x), y)) x * w (a, y)) +
        ∫ y, dx i (fun y ↦ k (z, y) * ℓ i (a, y)) y * w (a, y))) +
      (∫ y, (W z - W (a, y)) * k (z, y) * w (a, y)) := by
  intro K P dt T v d c β γ m ℓ W z dx
  have hc : ContDiff ℝ ∞ c :=
    ((ContDiff.sum fun i _ ↦ gapDirectional_contDiff (hB i) _).div_const 2).add contDiff_const
  have hβ (i : Fin 3) : ContDiff ℝ ∞ (β i) := contDiff_const.mul (hB i)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.mul hc
  have hm (i j : Fin 3) : ContDiff ℝ ∞ (m i j) := ((hB i).mul (hB j)).sub (hg i j)
  have hℓ (i : Fin 3) : ContDiff ℝ ∞ (ℓ i) :=
    (((gapDirectional_contDiff (hB i) _).add (ContDiff.sum fun j _ ↦
      (hB j).mul (gapDirectional_contDiff (hB i) _))).add
        ((contDiff_const.mul hc).mul (hB i))).sub
          (ContDiff.sum fun j _ ↦ gapDirectional_contDiff (hg j i) _)
  have hW : ContDiff ℝ ∞ W :=
    (((gapDirectional_contDiff hc _).add (ContDiff.sum fun i _ ↦
      (hB i).mul (gapDirectional_contDiff hc _))).add (hc.pow 2)).add hV
  have hKw := contDiff_physicalLevelKernelTest hk hw hwc
  have hdx {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
      (fun y ↦ d i f (a, y)) = dx i (fun y ↦ f (a, y)) :=
    funext fun y ↦ gapSpatialDerivative_eq_slice hf a y (v i)
  have htx {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) :
      (fun y ↦ dt f (a, y)) = fun y ↦ deriv (fun t ↦ f (t, y)) a :=
    funext fun y ↦ gapTimeDerivative_eq_deriv hf a y
  have hmix (i : Fin 3) :
      β i z * d i (dt (K w)) z - K (β i * d i (dt w)) z =
        β i z * (∫ y, dx i (fun x ↦ T k ((a, x), y)) x * w (a, y)) +
          (β i z * (∫ y, dx i (fun x ↦ k ((a, x), y)) x * dt w (a, y)) +
            ∫ y, dx i (fun y ↦ k (z, y) * β i (a, y)) y * dt w (a, y)) := by
    have hwt := (physicalLevelTimeDerivative_test hw).1
    have hkt := (physicalLevelTimeDerivative_test hKw).1
    change β i z * (fun y ↦ d i (dt (K w)) (a, y)) x -
      (∫ y, k (z, y) * (β i (a, y) * (fun y ↦ d i (dt w) (a, y)) y)) = _
    rw [hdx hkt i, hdx hwt i, htx hKw]
    exact physicalLevelKernelTest_mixed_commutator hk hw hwc
      ((hβ i).comp (contDiff_const.prodMk contDiff_id)) a x (v i)
  have hsp₂ (i j : Fin 3) :
      m i j z * d i (d j (K w)) z - K (m i j * d i (d j w)) z =
        m i j z * (∫ y, dx i (dx j (fun x ↦ k ((a, x), y))) x * w (a, y)) -
          ∫ y, dx j (dx i (fun y ↦ k (z, y) * m i j (a, y))) y * w (a, y) := by
    have hs₁ : ContDiff ℝ ∞ (d j (K w)) := gapDirectional_contDiff hKw _
    have hs₂ : ContDiff ℝ ∞ (d j w) := gapDirectional_contDiff hw _
    change m i j z * (fun y ↦ d i (d j (K w)) (a, y)) x -
      (∫ y, k (z, y) * (m i j (a, y) * (fun y ↦ d i (d j w) (a, y)) y)) = _
    rw [hdx hs₁ i, hdx hs₂ i, hdx hKw j, hdx hw j]
    exact physicalLevelKernelTest_space_second_commutator hk hw hwc
      ((hm i j).comp (contDiff_const.prodMk contDiff_id)) a x (v i) (v j)
  have hsp (i : Fin 3) :
      ℓ i z * d i (K w) z - K (ℓ i * d i w) z =
        ℓ i z * (∫ y, dx i (fun x ↦ k ((a, x), y)) x * w (a, y)) +
          ∫ y, dx i (fun y ↦ k (z, y) * ℓ i (a, y)) y * w (a, y) := by
    change ℓ i z * (fun y ↦ d i (K w) (a, y)) x -
      (∫ y, k (z, y) * (ℓ i (a, y) * (fun y ↦ d i w (a, y)) y)) = _
    rw [hdx hKw i, hdx hw i]
    exact physicalLevelKernelTest_space_commutator hk hw hwc
      ((hℓ i).comp (contDiff_const.prodMk contDiff_id)) a x (v i)
  have ht : γ z * dt (K w) z - K (γ * dt w) z =
      γ z * physicalLevelKernelTest (T k) w z + ∫ y, (γ z - γ (a, y)) * k (z, y) * dt w (a, y) := by
    change γ z * dt (K w) (a, x) - K (γ * dt w) z = _
    rw [congrFun (htx hKw) x]
    exact physicalLevelKernelTest_time_commutator hk hw hwc hγ.continuous a x
  have hpot : W z * K w z - K (W * w) z =
      ∫ y, (W z - W (a, y)) * k (z, y) * w (a, y) :=
    physicalLevelKernelTest_potential_commutator hk.continuous hw.continuous hwc hW.continuous z
  have h := physicalLevelOperator_kernel_commutator_expand hB hg hV hw hwc hk b a x
  change P (K w) z - K (P w) z =
    (physicalLevelKernelTest (T (T k)) w z + 2 * physicalLevelKernelTest (T k) (dt w) z) +
      (∑ i, (β i z * d i (dt (K w)) z - K (β i * d i (dt w)) z)) +
      (γ z * dt (K w) z - K (γ * dt w) z) +
      (∑ i, ∑ j, (m i j z * d i (d j (K w)) z - K (m i j * d i (d j w)) z)) +
      (∑ i, (ℓ i z * d i (K w) z - K (ℓ i * d i w) z)) +
      (W z * K w z - K (W * w) z) at h
  rw [h]
  simp only [hmix, hsp₂, hsp, ht, hpot]

end NLW
