module

public import NLW.Scalar.LevelSeparatedTerms

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic.Ring

/-! # Properly supported midpoint cutoffs for physical level tests -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Convolution Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space
local notation "norm₂" => fun {E : Type} [NormedAddCommGroup E] (f : Space → E) ↦
  lpNorm f 2 volume

/-- The physical midpoint kernels for the successive high cutoffs of the level schedule. -/
@[expose] def levelPhysicalCutoffKernels (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℕ → ℝ) (i : ℕ) : KS → ℝ :=
  levelMidpointLowKernel r H g (lo i) (hi i)

private theorem contDiff_levelScheduleScale (h δ : ℝ) :
    ContDiff ℝ ∞ (sourceScheduleScale h δ) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- The differential adjoint of the weighted inverse with the physical midpoint test encoding.
The same compact time window works for all stages and for the adjoint image. -/
theorem physical_level_midpoint_local_encoding
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {A t K : ℕ → ℝ} {γ h δ s a₀ b : ℝ} {R r c : ℝ} {x₀ : Space}
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ)
    (hh : 0 < h) (hh₁ : h < 1) (ha₀ : 0 ≤ a₀) (hr : 0 < r)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (lo hi : ℕ → ℝ) (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i)
    (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) :
    let q := physicalLevelTestPairs (sourceScheduleScale h δ) A
      (levelPhysicalCutoffKernels r (sourceScheduleScale h δ) g lo hi) (w : ST → ℝ)
    let U := weightedLevelTestFourier (physicalLevelAdjoint _ hB hg hV b w)
    ∃ T : ℝ, 0 ≤ T ∧
      (∀ z : ST, (q 0 z.1 z.2).fst = japaneseBracket z.2 • weightedLevelTestFourier w z) ∧
      (∀ a ∉ Icc 0 T, ∀ i, q i a = 0) ∧
      (∀ z : ST, z.1 ∉ Icc 0 T → U z = 0) ∧
      (∀ a i, a < A i - Real.sqrt (A i) → q (i + 1) a = 0) ∧
      (∀ a j, MemLp (q j a) 2 (volume : Measure Space)) ∧
      MemLp (fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
        (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hstart t K γ h δ s (z.1, ξ)))
        (q 0 z.1) z.2) 2 (sourceTailMeasure a₀) ∧
      (∀ j, MemLp (fun z : ST ↦ Real.exp (-smoothLevel γ (δ / 32) A t j z.1) •
        (q j z.1 - q (j + 1) z.1) z.2) 2 (sourceTailMeasure a₀)) := by
  let H := sourceScheduleScale h δ
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  exact physical_level_local_encoding hstart ht hA hδ hh hh₁ ha₀ hr.le hB hg hV _
    (fun i ↦ contDiff_levelMidpointLowKernel (contDiff_levelScheduleScale h δ) hHp
      hg hc hEll (hlo i) (hhi i))
    (fun i z y hy ↦ levelMidpointLowKernel_eq_zero_of_lt_dist hr H g (lo i) (hi i) z y hy) w

/-- The velocity of the activated physical high cutoff includes both the differentiated
midpoint kernel and the derivative of the activation ramp. -/
theorem physicalLevelTimeDerivative_localized_midpoint
    {r A lo hi c : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    let θ := fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)
    let pDot := levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi)
    physicalLevelTimeDerivative (physicalLevelLocalizedTest A (levelMidpointLowKernel r H g lo hi) w)
      (a, x) =
      deriv θ a * levelMidpointHighCutoff r H g lo hi w (a, x) +
        θ a * (levelMidpointHighCutoff r H g lo hi (physicalLevelTimeDerivative w) (a, x) -
          physicalLevelKernelTest (physicalLevelWeylKernel (levelMidpointDiagonal r) pDot) w
            (a, x)) := by
  intro θ pDot
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hk := contDiff_levelMidpointLowKernel (r := r) hH hHp hg hc hEll hlo hhi
  have hv : ContDiff ℝ ∞
      (physicalLevelLocalizedTest A (levelMidpointLowKernel r H g lo hi) w) :=
    (hθ.comp contDiff_fst).mul (hw.sub (contDiff_physicalLevelKernelTest hk hw hwc))
  have he : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a x)
  have hs := (hv.differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a he
  have hp := (hθ.differentiable (by simp) a).hasDerivAt.mul
    (hasDerivAt_levelMidpointHighCutoff_time (r := r) hH hHp hg hc hEll hlo hhi hw hwc a x)
  exact hs.unique hp


/-- The physical error from replacing the untruncated midpoint kernel by its
diagonally supported version, at a fixed time. -/
@[expose] def physicalLevelTruncationError (r : ℝ) (p : KS → ℝ) (a : ℝ)
    (u : Space → ℂ) (x : Space) : ℂ :=
  ∫ y, ((physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) -
    (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ)) * u y

private theorem levelMidpointDiagonal_mem_Icc (r : ℝ) (x : Space) :
    levelMidpointDiagonal r x ∈ Icc (0 : ℝ) 1 := by
  unfold levelMidpointDiagonal
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- Spatial truncation preserves integrability and its arbitrary-order L²
gain passes to the Fourier slice. The seminorms can be those of the original
symbol or of its actual time derivative. -/
theorem physical_level_fourier_truncation_bound {S : Set Space} (hS : IsCompact S)
    {r H B : ℝ} (hr : 0 < r) (hH : 0 < H) (hH₁ : H ≤ 1) (hB : 0 ≤ B)
    {p : KS → ℝ} (hp : Measurable p) (hP : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    {m d : ℕ} (hm : m + 8 ≤ 2 * d) (a : ℝ)
    {u : Space → ℂ} (hu : Measurable u) (hu₁ : Integrable u) (hu₂ : MemLp u 2 volume) :
    let b := fun z ξ ↦ (p ((a, z), H⁻¹ • ξ) : ℂ)
    (∀ z, ContDiff ℝ (2 * d : ℕ) (b z)) →
    (∀ z, tsupport (b z) ⊆ S) →
    (∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (b z) ξ‖ ≤ B) →
    let e := physicalLevelTruncationError r p a u
    Integrable e ∧ MemLp (𝓕 e) 2 volume ∧ norm₂ (𝓕 e) ≤
      (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant) *
        H ^ m * norm₂ u := by
  intro b hs hc hb e
  let χ := levelMidpointDiagonal r
  let ρ := r / 2
  have hNear (x : Space) (hx : ‖x‖ < ρ) : χ x = 1 := levelMidpointDiagonal_eq_one hr hx.le
  have hχ := levelMidpointDiagonal_mem_Icc r
  have hχm := (contDiff_levelMidpointDiagonal r).continuous.measurable
  have hparam : Measurable (fun t : Space × Space ↦ ((a, t.1), H⁻¹ • t.2)) :=
    (measurable_const.prodMk measurable_fst).prodMk
      ((continuous_const_smul H⁻¹).measurable.comp measurable_snd)
  have hbM : Measurable (Function.uncurry b) :=
    Complex.continuous_ofReal.measurable.comp (hp.comp hparam)
  have hkM := measurable_levelKernelTruncation (H := H) hχm hbM
  have heq (x : Space) : e x = ∫ y, levelKernelTruncation H χ b x y * u y := by
    apply integral_congr_ae
    exact .of_forall fun y ↦ congrArg (fun z : ℂ ↦ z * u y)
      (physicalLevelWeylKernel_sub_untruncated_eq hH χ hP hEven a x y)
  let Cd := compactFourierDecayConstant d S * B * (min ρ 1)⁻¹ ^ (m + 3) * H ^ m
  let M := fun x : Space ↦ Cd * japaneseBracket x ^ (-5 : ℤ)
  have hCd : 0 ≤ Cd := by
    unfold Cd compactFourierDecayConstant
    positivity
  have hM₀ (x : Space) : 0 ≤ M x :=
    mul_nonneg hCd (zpow_nonneg (japaneseBracket_pos x).le _)
  have hM : Integrable M := integrable_weyl_moment_majorant.const_mul Cd
  have hmajor (x y : Space) :
      ‖levelKernelTruncation H χ b x y * u y‖ ≤ M (x - y) * ‖u y‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_levelKernelTruncation_le hS hH hH₁ (half_pos hr) hB hχ hNear hm hs hc hb x y)
      (norm_nonneg _)
  have hint : Integrable (fun q : Space × Space ↦ levelKernelTruncation H χ b q.1 q.2 * u q.2)
      ((volume : Measure Space).prod volume) := by
    apply Integrable.mono (hu₁.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hM)
      ((hkM.mul (hu.comp measurable_snd)).aestronglyMeasurable)
    exact .of_forall fun ⟨x, y⟩ ↦ by
      change ‖levelKernelTruncation H χ b x y * u y‖ ≤ ‖‖u y‖ * M (x - y)‖
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (hM₀ _)), mul_comm ‖u y‖]
      exact hmajor x y
  have he₁ : Integrable e := hint.integral_prod_left.congr (.of_forall fun x ↦ (heq x).symm)
  obtain ⟨he₂, heN⟩ := physical_level_kernel_truncation_memLp hS hH hH₁ (half_pos hr) hB
    hχm hχ hNear hP hEven hm a hp hu hu₂ hs hc hb
  obtain ⟨hf, hnorm⟩ := memLp_fourier_and_lpNorm_eq he₁ he₂
  exact ⟨he₁, hf, hnorm.trans_le heN⟩


private theorem fourier_sub_integrable {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space) :
    𝓕 (fun x ↦ f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

/-- The physical high cutoff equals the untruncated high action minus the
Fourier transform of the low-kernel truncation error. This identity works
unchanged for the differentiated low symbol when used on a fixed time slice. -/
theorem fourier_physicalLevel_high_eq_untruncated_sub
    {r a : ℝ} {p : KS → ℝ} {u : Space → ℂ}
    (hu : Integrable u)
    (hproper : Integrable (fun x ↦ ∫ y,
      (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y))
    (herror : Integrable (physicalLevelTruncationError r p a u))
    (hcut : ∀ x, Integrable (fun y ↦
      (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y))
    (hfree : ∀ x, Integrable (fun y ↦
      (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y))
    (ξ : Space) :
    (𝓕 (fun x ↦ u x - ∫ y,
        (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y)) ξ =
      (𝓕 (fun x ↦ u x - ∫ y,
        (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y)) ξ -
      𝓕 (physicalLevelTruncationError r p a u) ξ := by
  let v := fun x ↦ ∫ y, (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) * u y
  let v₀ := fun x ↦ ∫ y, (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y
  let e := physicalLevelTruncationError r p a u
  have hev (x : Space) : e x = v x - v₀ x := by
    simp only [e, physicalLevelTruncationError, sub_mul]
    exact integral_sub (hcut x) (hfree x)
  have heq : (fun x ↦ u x - v₀ x) = fun x ↦ (u x - v x) + e x := by
    funext x
    rw [hev]
    ring
  change 𝓕 (fun x ↦ u x - v x) ξ = 𝓕 (fun x ↦ u x - v₀ x) ξ - 𝓕 e ξ
  rw [show (fun x ↦ u x - v x) = (fun x ↦ u x - v₀ x) - e by
    funext x
    rw [Pi.sub_apply, hev]
    ring]
  have h₀ : Integrable (fun x ↦ u x - v₀ x) := by
    rw [heq]
    exact (hu.sub hproper).add herror
  exact fourier_sub_integrable h₀ herror ξ

private theorem levelBadOutput_add_pair {L F : ℝ} {Fp : Space → ℝ}
    (q e : Space → WithLp 2 (ℂ × ℂ)) :
    levelBadOutput L F Fp (q + e) = levelBadOutput L F Fp q + levelBadOutput L F Fp e := by
  funext ξ
  by_cases h : Fp ξ < F <;> simp [levelBadOutput, levelWeightedOutput, h, smul_add]

/-- The bad-output norm of a properly supported pair is bounded by the Fourier
Weyl estimate and the reweighted physical truncation error. The two terms in
the correction are the displacement and the full velocity error. -/
theorem physical_level_bad_output_add_truncation {n i j : ℕ} {K Δ : ℕ → ℝ}
    {H C F₀ B D : ℝ} {S : Set Space} (hS : IsCompact S)
    (hK : Monotone K) (hiK : 0 < K i) (hC : 2 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ (
      0 < H → H ≤ Real.exp (-1) → 0 ≤ B → 0 ≤ D → j ≤ n → j ≤ i →
      (∀ l, 0 ≤ Δ l) → (∀ l ∈ Finset.Icc 1 n, Δ l ≤ Real.log H⁻¹ / 32) →
      ∀ {p pDot b bDot},
      LevelWeylSymbolBounds S H (K i) C B (n + 11) p b →
      LevelWeylSymbolBounds S H (K i) C B (n + 11) pDot bDot →
      ∀ {w wDot U e eDot : Space → ℂ}, Measurable w → Measurable wDot →
      MemLp (fun ξ ↦ annularTailPlus (Finset.Icc 1 n) K Δ F₀ C H ξ •
        (japaneseBracket ξ • w ξ)) 2 volume →
      MemLp (fun ξ ↦ annularTailVelocity (Finset.Icc 1 n) K Δ F₀ C H ξ • wDot ξ) 2 volume →
      MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 n) K Δ F₀ C H ξ • U ξ) 2 volume →
      MemLp e 2 volume → MemLp eDot 2 volume →
      norm₂ e + norm₂ eDot ≤ D * H ^ (n + 6) * annularTailMass w wDot U →
      let q := levelWeylCutoffPair H p pDot b bDot w wDot + levelIdentityPair H e eDot
      let Fp := fun ξ ↦ Real.log (thresholdWeightPlus (Finset.Icc 1 n) K Δ F₀ C H
        (japaneseBracket ξ))
      let F := F₀ + ∑ l ∈ Finset.Icc 1 j, Δ l
      let v := levelBadOutput (Real.log H⁻¹) F Fp q
      MemLp v 2 volume ∧ norm₂ v ≤
        (M * B + 2 * D * max 1 (K j / C)) * H ^ 3 *
          (annularTailX (Finset.Icc 1 n) K Δ F₀ C H w wDot +
            annularTailY (Finset.Icc 1 n) K Δ F₀ C H U)) := by
  obtain ⟨M, hM, hmain⟩ := physical_level_bad_output_single (n := n) hS hK hiK hC
  refine ⟨M, hM, ?_⟩
  intro hH hsmall hB hD hj hji hΔ hcap p pDot b bDot hp hpDot w wDot U e eDot
    hw hwDot hw₂ hwDot₂ hU₂ he heDot herror q Fp F v
  obtain ⟨hm, hb⟩ := hmain hH hsmall hB hj hji hΔ hcap hp hpDot hw hwDot hw₂ hwDot₂ hU₂
  obtain ⟨hmE, hbE⟩ := level_bad_output_truncation_reweight hH hsmall hD hj hK
    (zero_lt_two.trans_le hC) hΔ hcap hw₂ hwDot₂ hU₂ he heDot herror
  rw [show v = levelBadOutput (Real.log H⁻¹) F Fp
      (levelWeylCutoffPair H p pDot b bDot w wDot) +
      levelBadOutput (Real.log H⁻¹) F Fp (levelIdentityPair H e eDot) from
    levelBadOutput_add_pair _ _]
  refine ⟨hm.add hmE, (lpNorm_add_le hm (by norm_num)).trans ?_⟩
  exact (add_le_add hb hbE).trans_eq (by ring)


/-- At level zero the bad-output region is empty for both neighboring
physical midpoint tests, including the activated first cutoff. -/
theorem physical_level_midpoint_bad_output_zero
    {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (K : ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (γ h C a r : ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℕ → ℝ) (w : ST → ℝ) :
    let q := physicalLevelTestPairs (sourceScheduleScale h δ) A
      (levelPhysicalCutoffKernels r (sourceScheduleScale h δ) g lo hi) w
    let bad := levelBadOutput (levelDelayLog h δ a) (smoothLevel γ (δ / 32) A t 0 a)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hstart t K γ h δ C⁻¹ (a, ξ)))
    bad (q 0 a) = 0 ∧ bad (q 1 a) = 0 := by
  intro q bad
  exact ⟨physicalLevelTestPairs_bad_output_zero ht hgap hstart K hδ γ h C a _ w 0,
    physicalLevelTestPairs_bad_output_zero ht hgap hstart K hδ γ h C a _ w 1⟩


/-- The differentiated metric complement is even in frequency. -/
theorem levelMidpointTimeDerivative_metricComplement_even
    (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ) (z : ST) :
    Function.Even (fun ξ ↦ levelMidpointTimeDerivative
      (physicalLevelMetricComplement H g lo hi) (z, ξ)) := by
  intro ξ
  unfold levelMidpointTimeDerivative
  have he : (fun a ↦ physicalLevelMetricComplement H g lo hi ((a, z.2), -ξ)) =
      fun a ↦ physicalLevelMetricComplement H g lo hi ((a, z.2), ξ) :=
    funext fun a ↦ physicalLevelMetricComplement_even H g lo hi (a, z.2) ξ
  exact congrArg (fun f : ℝ → ℝ ↦ deriv f z.1) he

/-- The first time derivative of the physical midpoint kernel satisfies the
same Fourier truncation bound, with the scaled seminorms of the derivative
at fixed physical frequency. -/
theorem physical_level_differentiated_fourier_truncation_bound
    {S : Set Space} (hS : IsCompact S) {r B lo hi c : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) {m d : ℕ} (hm : m + 8 ≤ 2 * d)
    (a : ℝ) (hH₁ : H a ≤ 1) {u : Space → ℂ}
    (hu : Measurable u) (hu₁ : Integrable u) (hu₂ : MemLp u 2 volume) :
    let pDot := levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi)
    let bDot := fun z ξ ↦ (pDot ((a, z), (H a)⁻¹ • ξ) : ℂ)
    (∀ z, tsupport (bDot z) ⊆ S) →
    (∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k (bDot z) ξ‖ ≤ B) →
    let e := physicalLevelTruncationError r pDot a u
    Integrable e ∧ MemLp (𝓕 e) 2 volume ∧ norm₂ (𝓕 e) ≤
      (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant) *
        (H a) ^ m * norm₂ u := by
  intro pDot bDot hs hb
  have hp := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hpDot : ContDiff ℝ ∞ pDot := contDiff_levelMidpointTimeDerivative hp
  have hsupp (t : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 t, ∀ x ξ : Space, ξ ∉ F → pDot ((b, x), ξ) = 0 := by
    obtain ⟨F, hF, hFa⟩ :=
      physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi t
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support hFa⟩
  exact physical_level_fourier_truncation_bound hS hr (hHp a) hH₁ hB hpDot.continuous.measurable
    (integrable_physicalLevelWeyl_slice hpDot.continuous hsupp)
    (levelMidpointTimeDerivative_metricComplement_even H g lo hi)
    hm a hu hu₁ hu₂
    (fun z ↦ (Complex.ofRealCLM.contDiff.comp
      (hpDot.comp (contDiff_const.prodMk (contDiff_id.const_smul (H a)⁻¹)))).of_le
        (WithTop.coe_le_coe.mpr (le_top : ((2 * d : ℕ) : WithTop ℕ) ≤ ⊤)))
    hs hb


/-- The untruncated low midpoint action splits into an exterior Fourier
multiplier and the ordinary Fourier Weyl action of the spatial remainder. -/
theorem fourier_physicalLevel_untruncated_low
    {p : KS → ℝ} {a : ℝ} {ext : Space → ℂ} {u : Space → ℂ}
    (hp : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (he : Continuous ext) (he₁ : Integrable ext) (heF : Integrable (𝓕 ext))
    (hu : Continuous u) (hu₁ : Integrable u) (huF : Integrable (𝓕 u))
    {M : ℝ} (huB : ∀ x, ‖u x‖ ≤ M) (ξ : Space) :
    let b := fun z η ↦ (p ((a, z), η) : ℂ) - ext η
    (∀ z, Continuous (b z)) →
    (∀ z, Integrable (𝓕 (b z))) →
    Measurable (fun q : Space × Space ↦ 𝓕⁻ (b q.1) q.2) →
    Integrable (fun q : Space × Space ↦ 𝓕⁻ (b q.1) q.2)
      ((volume : Measure Space).prod volume) →
    (∀ x, Integrable (fun y ↦ 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y)) →
    let low := fun x ↦ ∫ y, (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y
    Integrable low ∧ 𝓕 low ξ =
      ext ξ * 𝓕 u ξ + weylFourierOp volume (windowSpatialFourier b) (𝓕 u) ξ := by
  intro b hb hbF hk hk₁ hslice low
  have hb₁ (z : Space) : Integrable (b z) := (hp (a, z)).sub he₁
  let v := fun x ↦ ∫ y, 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y
  let L := ContinuousLinearMap.mul ℂ ℂ
  let f := 𝓕⁻ ext
  have hf : Integrable f := by
    have hneg : MeasurePreserving (fun x : Space ↦ -x) volume volume :=
      (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
    rw [show f = (𝓕 ext) ∘ (fun x : Space ↦ -x) from
      funext (Real.fourierInv_eq_fourier_neg ext)]
    exact hneg.integrable_comp_of_integrable heF
  have hconv (x : Space) : (∫ y, f (x - y) * u y) = (f ⋆[L] u) x := by
    exact (MeasureTheory.convolution_eq_swap (L := L)).symm
  have hmajor : Integrable (fun q : Space × Space ↦
      𝓕⁻ (b ((1 / 2 : ℝ) • (q.1 + q.2))) (q.1 - q.2)) (volume.prod volume) := by
    let k := fun q : Space × Space ↦ 𝓕⁻ (b q.1) q.2
    let s := fun q : Space × Space ↦ ((1 / 2 : ℝ) • (q.1 + q.2), q.1 - q.2)
    have hs : Measurable s :=
      ((continuous_const_smul (1 / 2 : ℝ)).comp (continuous_fst.add continuous_snd)).measurable.prodMk
        (measurable_fst.sub measurable_snd)
    apply (integrable_prod_iff (hk.comp hs).aestronglyMeasurable).2
    have hs' (x y : Space) : s (x, y) = (x - (1 / 2 : ℝ) • (x - y), x - y) := by
      simp only [s, smul_add, smul_sub, Prod.mk.injEq, and_true]
      module
    -- Integration in the relative position followed by the midpoint is volume preserving.
    have hshift : Integrable (fun q : Space × Space ↦ k (q.2 - (1 / 2 : ℝ) • q.1, q.1))
        (volume.prod volume) := by
      have hh : Measurable (fun q : Space × Space ↦ (q.2 - (1 / 2 : ℝ) • q.1, q.1)) :=
        (measurable_snd.sub ((continuous_const_smul (1 / 2 : ℝ)).measurable.comp
          measurable_fst)).prodMk measurable_fst
      apply (integrable_prod_iff (hk.comp hh).aestronglyMeasurable).2
      refine ⟨?_, ?_⟩
      · filter_upwards [hk₁.prod_left_ae] with d hd
        exact hd.comp_sub_right ((1 / 2 : ℝ) • d)
      · refine hk₁.integral_norm_prod_right.congr (.of_forall fun d ↦ ?_)
        exact (integral_sub_right_eq_self (fun x ↦ ‖k (x, d)‖) ((1 / 2 : ℝ) • d)).symm
    refine ⟨?_, ?_⟩
    · filter_upwards [hshift.prod_left_ae] with x hx
      have hm := (volume : Measure Space).measurePreserving_sub_left x
      exact (hm.integrable_comp_of_integrable hx).congr (.of_forall fun y ↦ by
        change k (x - (1 / 2 : ℝ) • (x - y), x - y) = k (s (x, y))
        rw [hs'])
    · refine hshift.integral_norm_prod_right.congr (.of_forall fun x ↦ ?_)
      change (∫ d, ‖k (x - (1 / 2 : ℝ) • d, d)‖) = ∫ y, ‖k (s (x, y))‖
      simp_rw [hs']
      exact (integral_sub_left_eq_self (fun d ↦ ‖k (x - (1 / 2 : ℝ) • d, d)‖) volume x).symm
  have hv : Integrable v := by
    have hv' : Integrable (fun q : Space × Space ↦
        𝓕⁻ (b ((1 / 2 : ℝ) • (q.1 + q.2))) (q.1 - q.2) * u q.2) (volume.prod volume) := by
      apply Integrable.mono' (hmajor.norm.const_mul M)
        (hmajor.aestronglyMeasurable.mul (hu.measurable.comp measurable_snd).aestronglyMeasurable)
      exact .of_forall fun ⟨x, y⟩ ↦ by
        change ‖𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y‖ ≤ _
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_left (huB y) (norm_nonneg _)).trans_eq (mul_comm _ _)
    exact hv'.integral_prod_left
  have hfCont : Continuous f :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (-(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)).continuous₂ he₁
  have hsplit : low = (f ⋆[L] u) + v := by
    unfold low
    funext x
    have hc : Integrable (fun y ↦ f (x - y) * u y) :=
      ((((volume : Measure Space).measurePreserving_sub_left x).integrable_comp_of_integrable hf).norm.const_mul M).mono
        ((hfCont.comp (continuous_const.sub continuous_id)).mul hu
          |>.aestronglyMeasurable)
        (.of_forall fun y ↦ by
          simp only [Function.comp_apply, norm_mul]
          rw [Real.norm_of_nonneg ((norm_nonneg (u y)).trans (huB y)),
            Real.norm_of_nonneg (norm_nonneg _), mul_comm M]
          exact mul_le_mul_of_nonneg_left (huB y) (norm_nonneg _))
    simp only [Pi.add_apply, v, ← hconv x, ← integral_add hc (hslice x)]
    apply integral_congr_ae
    exact .of_forall fun y ↦ by
      dsimp only [f, b]
      rw [physicalLevelWeylKernel_eq_inverse_fourier _ (hp _) hEven,
        Complex.ofReal_one, one_mul, ← add_mul, Real.fourierInv_eq_fourier_neg,
        Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
        fourier_sub_integrable (hp _) he₁]
      dsimp only
      ring
  rw [hsplit]
  refine ⟨(hf.integrable_convolution L hu₁).add hv, ?_⟩
  have hadd : 𝓕 ((f ⋆[L] u) + v) ξ = 𝓕 (f ⋆[L] u) ξ + 𝓕 v ξ := by
    simp only [Real.fourier_eq, Pi.add_apply, smul_add]
    exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 (hf.integrable_convolution L hu₁))
      ((Real.fourierIntegral_convergent_iff ξ).2 hv)
  rw [hadd, Real.fourier_mul_convolution_eq hf hu₁, he.fourier_fourierInv_eq he₁ heF]
  exact congrArg (_ + ·) (fourier_level_midpoint_integral hb hb₁ hbF hk hk₁ hu hu₁ huF huB ξ)


/-- The annular norms in the separated estimates are exactly the scheduled
uncut test and adjoint norms at the current time. -/
theorem physical_level_midpoint_scheduled_norms
    {A t K : ℕ → ℝ} {h δ γ C r a : ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hL : 0 ≤ levelDelayLog h δ a)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℕ → ℝ) (w : ST → ℝ) (U : Space → ℂ) :
    let H := sourceScheduleScale h δ
    let I := Finset.Icc 1 (delayedLevelCount A hstart a)
    let K' := fun l ↦ K (l - 1)
    let Δ := fun l ↦ smoothStageIncrement A t δ (l - 1) a
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let uDot := fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
    MemLp (fun ξ ↦ annularTailPlus I K' Δ (γ * a) C (H a) ξ •
      (japaneseBracket ξ • u ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity I K' Δ (γ * a) C (H a) ξ • uDot ξ) 2 volume →
    let q := physicalLevelTestPairs H A (levelPhysicalCutoffKernels r H g lo hi) w
    norm₂ (levelWeightedOutput (levelDelayLog h δ a)
        (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hstart t K γ h δ C⁻¹ (a, ξ))) (q 0 a)) =
      annularTailX I K' Δ (γ * a) C (H a) u uDot ∧
    norm₂ (fun ξ ↦ (weightedLevelFrequencyWeight hstart t K γ h δ C (a, ξ))⁻¹ • U ξ) =
      annularTailY I K' Δ (γ * a) C (H a) U := by
  intro H I K' Δ u uDot hu huDot q
  constructor
  · rw [show q 0 a = levelIdentityPair (H a) u uDot from
        physicalLevelTestPairs_zero_eq_identity H A _ w a]
    simp_rw [weightedLevelFrequencyWeight_eq_stage ht hgap hstart]
    exact lpNorm_levelIdentityPair_weighted I K' Δ (γ * a) C hL hu huDot
  · unfold annularTailY annularTailMinus thresholdWeightMinus
    simp_rw [weightedLevelFrequencyWeight_eq_stage ht hgap hstart]
    rfl


/-- The product rule for the activated high cutoff with an arbitrary smooth
diagonal factor. In particular the constant factor gives the untruncated
velocity. -/
theorem physicalLevelTimeDerivative_localized_weyl
    {χ : Space → ℝ} {p : KS → ℝ} {w : ST → ℝ} (A : ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a : ℝ) (x : Space) :
    let θ := fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)
    let k := physicalLevelWeylKernel χ p
    let kDot := physicalLevelWeylKernel χ (levelMidpointTimeDerivative p)
    let wDot := physicalLevelTimeDerivative w
    physicalLevelTimeDerivative (physicalLevelLocalizedTest A k w) (a, x) =
      deriv θ a * (w (a, x) - physicalLevelKernelTest k w (a, x)) +
        θ a * (wDot (a, x) - physicalLevelKernelTest k wDot (a, x) -
          physicalLevelKernelTest kDot w (a, x)) := by
  intro θ k kDot wDot
  have hθ : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hk : ContDiff ℝ ∞ k := contDiff_physicalLevelWeylKernel hχ hp hs
  have hv : ContDiff ℝ ∞ (physicalLevelLocalizedTest A k w) :=
    (hθ.comp contDiff_fst).mul (hw.sub (contDiff_physicalLevelKernelTest hk hw hwc))
  have he : HasDerivAt (fun t : ℝ ↦ (t, x)) (1, 0) a :=
    HasDerivAt.prodMk (hasDerivAt_id a) (hasDerivAt_const a x)
  have hdk : levelMidpointTimeDerivative k = kDot := by
    funext q
    rcases q with ⟨⟨t, y⟩, z⟩
    exact (hasDerivAt_physicalLevelWeylKernel_time (χ := χ) hp (hs t) y z).deriv
  have htest := hasDerivAt_physicalLevelKernelTest_time hk hw hwc a x
  rw [hdk] at htest
  have hu := (hw.differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a he
  have hl := (hv.differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a he
  apply hl.unique
  exact ((hθ.differentiable (by simp) a).hasDerivAt.mul (hu.sub htest)).congr_deriv
    (by simp only [Pi.sub_apply, Function.comp_apply, wDot, physicalLevelTimeDerivative]; ring)

/-- The discrepancy of the two activated velocities is the sum of the three
truncation terms, from the ramp, the input derivative, and the kernel derivative. -/
theorem physicalLevelTimeDerivative_localized_truncation_sub
    {r : ℝ} {p : KS → ℝ} {w : ST → ℝ} (A : ℝ)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a : ℝ) (x : Space) :
    let θ := fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)
    let k := physicalLevelWeylKernel (levelMidpointDiagonal r) p
    let k₀ := physicalLevelWeylKernel (fun _ ↦ 1) p
    let kDot := physicalLevelWeylKernel (levelMidpointDiagonal r) (levelMidpointTimeDerivative p)
    let k₀Dot := physicalLevelWeylKernel (fun _ ↦ 1) (levelMidpointTimeDerivative p)
    let wDot := physicalLevelTimeDerivative w
    physicalLevelTimeDerivative (physicalLevelLocalizedTest A k w) (a, x) -
      physicalLevelTimeDerivative (physicalLevelLocalizedTest A k₀ w) (a, x) =
      -(deriv θ a * (physicalLevelKernelTest k w (a, x) - physicalLevelKernelTest k₀ w (a, x))) -
      θ a * (physicalLevelKernelTest k wDot (a, x) - physicalLevelKernelTest k₀ wDot (a, x) +
        (physicalLevelKernelTest kDot w (a, x) - physicalLevelKernelTest k₀Dot w (a, x))) := by
  intro θ k k₀ kDot k₀Dot wDot
  rw [physicalLevelTimeDerivative_localized_weyl A (contDiff_levelMidpointDiagonal r) hp hs hw hwc,
    physicalLevelTimeDerivative_localized_weyl A contDiff_const hp hs hw hwc]
  ring


/-- The displacement and velocity corrections on Fourier slices after
inserting the diagonal factor and activating the cutoff. -/
@[expose] def physicalLevelTruncationPair (r : ℝ) (p : KS → ℝ) (a θ θDot : ℝ)
    (u uDot : Space → ℂ) : (Space → ℂ) × (Space → ℂ) :=
  let e := 𝓕 (physicalLevelTruncationError r p a u)
  (-θ • e,
    -θDot • e - θ • (𝓕 (physicalLevelTruncationError r p a uDot) +
      𝓕 (physicalLevelTruncationError r (levelMidpointTimeDerivative p) a u)))

/-- The three Fourier truncation estimates give one bound for the activated
displacement and velocity corrections. The activation derivative enters
only through its absolute value. -/
theorem physical_level_truncation_pair_bound {r a θ θDot E : ℝ} {p : KS → ℝ}
    {u uDot : Space → ℂ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hE : 0 ≤ E) :
    let e := 𝓕 (physicalLevelTruncationError r p a u)
    let f := 𝓕 (physicalLevelTruncationError r p a uDot)
    let g := 𝓕 (physicalLevelTruncationError r (levelMidpointTimeDerivative p) a u)
    MemLp e 2 volume → MemLp f 2 volume → MemLp g 2 volume →
    norm₂ e ≤ E * norm₂ u → norm₂ f ≤ E * norm₂ uDot → norm₂ g ≤ E * norm₂ u →
    let correction := physicalLevelTruncationPair r p a θ θDot u uDot
    MemLp correction.1 2 volume ∧ MemLp correction.2 2 volume ∧
      norm₂ correction.1 + norm₂ correction.2 ≤
        (2 + |θDot|) * E * (norm₂ u + norm₂ uDot) := by
  intro e f g he hf hg heN hfN hgN correction
  change MemLp (-θ • e) 2 volume ∧ MemLp (-θDot • e - θ • (f + g)) 2 volume ∧ _
  refine ⟨he.const_smul _, (he.const_smul _).sub ((hf.add hg).const_smul _), ?_⟩
  change norm₂ (-θ • e) + norm₂ (-θDot • e - θ • (f + g)) ≤ _
  have hnorm (v : Space → ℂ) : norm₂ (θ • v) ≤ norm₂ v := by
    change lpNorm (θ • v) 2 volume ≤ lpNorm v 2 volume
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hθ.1]
    exact mul_le_of_le_one_left lpNorm_nonneg hθ.2
  have hneg : norm₂ (-θ • e) = norm₂ (θ • e) := by
    change lpNorm (-θ • e) 2 volume = lpNorm (θ • e) 2 volume
    rw [neg_smul, lpNorm_neg]
  have hvel := lpNorm_sub_le (g := θ • (f + g)) (he.const_smul (-θDot)) (by norm_num)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_neg] at hvel
  have hsum : norm₂ (f + g) ≤ norm₂ f + norm₂ g := lpNorm_add_le hf (by norm_num)
  calc
    _ ≤ norm₂ e + (|θDot| * norm₂ e + (norm₂ f + norm₂ g)) :=
      add_le_add (hneg.trans_le (hnorm e))
        (hvel.trans (add_le_add le_rfl ((hnorm _).trans hsum)))
    _ ≤ E * norm₂ u + (|θDot| * (E * norm₂ u) + (E * norm₂ uDot + E * norm₂ u)) :=
      add_le_add heN (add_le_add (mul_le_mul_of_nonneg_left heN (abs_nonneg _)) (add_le_add hfN hgN))
    _ ≤ _ := by
      have hn : 0 ≤ (1 + |θDot|) * E * norm₂ uDot :=
        mul_nonneg (mul_nonneg (by positivity) hE) lpNorm_nonneg
      nlinarith only [hn]


private theorem levelKernel_slice_integrable {k : KS → ℝ} {w : ST → ℝ}
    (hk : Continuous k) (hw : Continuous w) (hwc : HasCompactSupport w) (a : ℝ) (x : Space) :
    Integrable (fun y ↦ k ((a, x), y) * w (a, y)) := by
  apply ((hk.comp (continuous_const.prodMk continuous_id)).mul
    (hw.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
  intro y hy
  exact ⟨(a, y), subset_tsupport w (fun hz ↦ hy (mul_eq_zero_of_right _ hz)), rfl⟩

private theorem physicalLevelTruncationError_ofReal {r a : ℝ} {p : KS → ℝ} {w : ST → ℝ}
    (hk : Continuous (physicalLevelWeylKernel (levelMidpointDiagonal r) p))
    (hk₀ : Continuous (physicalLevelWeylKernel (fun _ ↦ 1) p))
    (hw : Continuous w) (hwc : HasCompactSupport w) (x : Space) :
    physicalLevelTruncationError r p a (fun y ↦ (w (a, y) : ℂ)) x =
      ((physicalLevelKernelTest (physicalLevelWeylKernel (levelMidpointDiagonal r) p) w (a, x) -
        physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) w (a, x) : ℝ) : ℂ) := by
  simp only [physicalLevelTruncationError, physicalLevelKernelTest, ← Complex.ofReal_sub,
    ← Complex.ofReal_mul, integral_complex_ofReal, sub_mul]
  rw [integral_sub (levelKernel_slice_integrable hk hw hwc a x)
    (levelKernel_slice_integrable hk₀ hw hwc a x)]

/-- The activated, supported cutoff and its velocity differ from their
untruncated versions by exactly the real kernel errors. These are the
physical functions whose transforms form the truncation pair. -/
theorem physicalLevel_localized_ofReal_sub_untruncated
    {r : ℝ} {p : KS → ℝ} {w : ST → ℝ} (A : ℝ)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a : ℝ) :
    let θ := fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)
    let v := physicalLevelLocalizedTest A (physicalLevelWeylKernel (levelMidpointDiagonal r) p) w
    let v₀ := physicalLevelLocalizedTest A (physicalLevelWeylKernel (fun _ ↦ 1) p) w
    let u := fun y ↦ (w (a, y) : ℂ)
    let uDot := fun y ↦ (physicalLevelTimeDerivative w (a, y) : ℂ)
    (fun x ↦ ((v (a, x) - v₀ (a, x) : ℝ) : ℂ)) =
      -θ a • physicalLevelTruncationError r p a u ∧
    (fun x ↦ ((physicalLevelTimeDerivative v (a, x) -
      physicalLevelTimeDerivative v₀ (a, x) : ℝ) : ℂ)) =
      -deriv θ a • physicalLevelTruncationError r p a u -
        θ a • (physicalLevelTruncationError r p a uDot +
          physicalLevelTruncationError r (levelMidpointTimeDerivative p) a u) := by
  intro θ v v₀ u uDot
  have hk := contDiff_physicalLevelWeylKernel (contDiff_levelMidpointDiagonal r) hp hs
  have hk₀ := contDiff_physicalLevelWeylKernel (χ := fun _ ↦ 1) contDiff_const hp hs
  have hsDot (b : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ t in 𝓝 b, ∀ x ξ : Space, ξ ∉ F → levelMidpointTimeDerivative p ((t, x), ξ) = 0 := by
    obtain ⟨F, hF, hFb⟩ := hs b
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support hFb⟩
  have hpDot := contDiff_levelMidpointTimeDerivative hp
  have hkDot := contDiff_physicalLevelWeylKernel (contDiff_levelMidpointDiagonal r) hpDot hsDot
  have hk₀Dot := contDiff_physicalLevelWeylKernel (χ := fun _ ↦ 1) contDiff_const hpDot hsDot
  obtain ⟨hwDot, hwdS⟩ := physicalLevelTimeDerivative_test hw
  have hwdc := hwc.of_isClosed_subset (isClosed_tsupport _) hwdS
  constructor
  · funext x
    simp only [Pi.smul_apply, u, physicalLevelTruncationError_ofReal hk.continuous hk₀.continuous
      hw.continuous hwc, v, v₀, physicalLevelLocalizedTest, θ, Complex.real_smul, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  · funext x
    rw [physicalLevelTimeDerivative_localized_truncation_sub A hp hs hw hwc]
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, u, uDot,
      physicalLevelTruncationError_ofReal hk.continuous hk₀.continuous hw.continuous hwc,
      physicalLevelTruncationError_ofReal hk.continuous hk₀.continuous hwDot.continuous hwdc,
      physicalLevelTruncationError_ofReal hkDot.continuous hk₀Dot.continuous hw.continuous hwc,
      θ, Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_add, neg_mul]

private theorem fourier_add_integrable {f g : Space → ℂ}
    (hf : Integrable f) (hg : Integrable g) (ξ : Space) :
    𝓕 (f + g) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_eq, Pi.add_apply, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private theorem fourier_real_smul (c : ℝ) (f : Space → ℂ) (ξ : Space) :
    𝓕 (c • f) ξ = c • 𝓕 f ξ := by
  simp only [Real.fourier_eq, Pi.smul_apply,
    smul_comm (Real.fourierChar _) c, integral_smul]

/-- The properly supported level test pair is the untruncated level test
pair plus the explicit Fourier correction, with the physical time derivative
in each velocity coordinate. -/
theorem physicalLevelCutoffPair_eq_untruncated_add
    {r : ℝ} {H : ℝ → ℝ} {p : KS → ℝ} {w : ST → ℝ} (A : ℝ)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a : ℝ) :
    let θ := fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)
    let v := physicalLevelLocalizedTest A (physicalLevelWeylKernel (levelMidpointDiagonal r) p) w
    let v₀ := physicalLevelLocalizedTest A (physicalLevelWeylKernel (fun _ ↦ 1) p) w
    let u := fun y ↦ (w (a, y) : ℂ)
    let uDot := fun y ↦ (physicalLevelTimeDerivative w (a, y) : ℂ)
    Integrable (fun x ↦ (v (a, x) : ℂ)) →
    Integrable (fun x ↦ (physicalLevelTimeDerivative v (a, x) : ℂ)) →
    Integrable (physicalLevelTruncationError r p a u) →
    Integrable (physicalLevelTruncationError r p a uDot) →
    Integrable (physicalLevelTruncationError r (levelMidpointTimeDerivative p) a u) →
    let e := physicalLevelTruncationPair r p a (θ a) (deriv θ a) u uDot
    (fun ξ ↦ physicalLevelCutoffPair H v (a, ξ)) =
      (fun ξ ↦ physicalLevelCutoffPair H v₀ (a, ξ)) + levelIdentityPair (H a) e.1 e.2 := by
  intro θ v v₀ u uDot hv hvDot he hf hg e
  let E := physicalLevelTruncationError r p a u
  let F := physicalLevelTruncationError r p a uDot
  let G := physicalLevelTruncationError r (levelMidpointTimeDerivative p) a u
  let vDot := physicalLevelTimeDerivative v
  let v₀Dot := physicalLevelTimeDerivative v₀
  obtain ⟨hd, hdDot⟩ := physicalLevel_localized_ofReal_sub_untruncated (r := r) A hp hs hw hwc a
  change (fun x ↦ ((v (a, x) - v₀ (a, x) : ℝ) : ℂ)) = -θ a • E at hd
  change (fun x ↦ ((vDot (a, x) - v₀Dot (a, x) : ℝ) : ℂ)) =
    -deriv θ a • E - θ a • (F + G) at hdDot
  simp only [Complex.ofReal_sub] at hd hdDot
  have hv₀ : Integrable (fun x ↦ (v₀ (a, x) : ℂ)) := by
    refine (hv.sub (he.smul (-θ a))).congr (.of_forall fun x ↦ ?_)
    have hx := congrFun hd x
    change (v (a, x) : ℂ) - (-θ a • E) x = (v₀ (a, x) : ℂ)
    rw [← hx]
    ring
  have hv₀Dot : Integrable (fun x ↦ (v₀Dot (a, x) : ℂ)) := by
    refine (hvDot.sub ((he.smul (-deriv θ a)).sub ((hf.add hg).smul (θ a)))).congr
      (.of_forall fun x ↦ ?_)
    have hx := congrFun hdDot x
    change (vDot (a, x) : ℂ) - (-deriv θ a • E - θ a • (F + G)) x = (v₀Dot (a, x) : ℂ)
    rw [← hx]
    ring
  have hx (ξ : Space) : weightedLevelTestFourier v (a, ξ) - weightedLevelTestFourier v₀ (a, ξ) =
      e.1 ξ := by
    rw [weightedLevelTestFourier, weightedLevelTestFourier, ← fourier_sub_integrable hv hv₀, hd,
      fourier_real_smul]
    rfl
  have hxDot (ξ : Space) : weightedLevelTestFourier vDot (a, ξ) -
      weightedLevelTestFourier v₀Dot (a, ξ) = e.2 ξ := by
    rw [weightedLevelTestFourier, weightedLevelTestFourier, ← fourier_sub_integrable hvDot hv₀Dot, hdDot]
    rw [show (-deriv θ a • E - θ a • (F + G)) =
      (fun x ↦ (-deriv θ a • E) x - (θ a • (F + G)) x) from rfl,
      fourier_sub_integrable (he.smul _) ((hf.add hg).smul _),
      fourier_real_smul, fourier_real_smul, fourier_add_integrable hf hg]
    rfl
  funext ξ
  simp only [Pi.add_apply, physicalLevelCutoffPair, levelIdentityPair, ← WithLp.toLp_add,
    Prod.mk_add_mk, ← smul_add]
  rw [← hx ξ, ← hxDot ξ, add_sub_cancel, add_sub_cancel]


/-- Absolute integrability data for the midpoint formula with a spatially
constant exterior symbol and a spatially varying remainder at a fixed time. -/
structure LevelMidpointFourierData (ext : Space → ℂ) (b : Space → Space → ℂ) : Prop where
  exterior_continuous : Continuous ext
  exterior_integrable : Integrable ext
  exterior_fourier_integrable : Integrable (𝓕 ext)
  frequency_continuous : ∀ z, Continuous (b z)
  frequency_fourier_integrable : ∀ z, Integrable (𝓕 (b z))
  inverse_kernel_measurable : Measurable (fun q : Space × Space ↦ 𝓕⁻ (b q.1) q.2)
  inverse_kernel_integrable : Integrable (fun q : Space × Space ↦ 𝓕⁻ (b q.1) q.2)
    ((volume : Measure Space).prod volume)

/-- The Fourier action of the untruncated real kernel on a compact test slice. -/
theorem physicalLevel_untruncated_kernelTest_fourier
    {p : KS → ℝ} {a : ℝ} {ext : Space → ℂ} {w : ST → ℝ}
    (hk : Continuous (physicalLevelWeylKernel (fun _ ↦ 1) p))
    (hp : ∀ z, Integrable (fun ξ ↦ (p (z, ξ) : ℂ)))
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hw : Continuous w) (hwc : HasCompactSupport w) :
    let u := fun x ↦ (w (a, x) : ℂ)
    let b := fun z η ↦ (p ((a, z), η) : ℂ) - ext η
    LevelMidpointFourierData ext b →
    Integrable (𝓕 u) →
    let v := physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) w
    Integrable (fun x ↦ (v (a, x) : ℂ)) ∧
    ∀ ξ, weightedLevelTestFourier v (a, ξ) =
      ext ξ * 𝓕 u ξ + weylFourierOp volume (windowSpatialFourier b) (𝓕 u) ξ := by
  intro u b hd huF v
  have hu : Continuous u := Complex.continuous_ofReal.comp
    (hw.comp (continuous_const.prodMk continuous_id))
  have huC : HasCompactSupport u := by
    apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
    intro x hx
    exact ⟨(a, x), subset_tsupport w (fun hz ↦ hx (by simp [u, hz])), rfl⟩
  have hu₁ : Integrable u := hu.integrable_of_hasCompactSupport huC
  obtain ⟨M, hM⟩ := huC.exists_bound_of_continuous hu
  have heq (x : Space) :
      (∫ y, (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y) =
        (v (a, x) : ℂ) := by
    simp only [v, physicalLevelKernelTest, u, ← Complex.ofReal_mul, integral_complex_ofReal]
  have hslice (x : Space) :
      Integrable (fun y ↦ 𝓕⁻ (b ((1 / 2 : ℝ) • (x + y))) (x - y) * u y) := by
    have hv₁ : Integrable (fun y ↦
        (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y) := by
      simp only [u, ← Complex.ofReal_mul]
      exact (levelKernel_slice_integrable hk hw hwc a x).ofReal
    have heC : Continuous (𝓕⁻ ext) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (-(innerSL ℝ : Space →L[ℝ] Space →L[ℝ] ℝ)).continuous₂ hd.exterior_integrable
    have hf : Integrable (fun y ↦ 𝓕⁻ ext (x - y) * u y) :=
      ((heC.comp (continuous_const.sub continuous_id)).mul hu).integrable_of_hasCompactSupport
        (huC.mono fun y hy hz ↦ hy (mul_eq_zero_of_right _ hz))
    refine (hv₁.sub hf).congr (.of_forall fun y ↦ ?_)
    change (physicalLevelWeylKernel (fun _ ↦ 1) p ((a, x), y) : ℂ) * u y -
      𝓕⁻ ext (x - y) * u y = _
    rw [physicalLevelWeylKernel_eq_inverse_fourier _ (hp _) hEven,
      Complex.ofReal_one, one_mul, ← sub_mul]
    congr 1
    simp only [Real.fourierInv_eq_fourier_neg, b]
    exact (fourier_sub_integrable (hp _) hd.exterior_integrable _).symm
  have hform (ξ : Space) := fourier_physicalLevel_untruncated_low hp hEven
    hd.exterior_continuous hd.exterior_integrable hd.exterior_fourier_integrable
    hu hu₁ huF hM ξ hd.frequency_continuous hd.frequency_fourier_integrable
    hd.inverse_kernel_measurable hd.inverse_kernel_integrable hslice
  refine ⟨(hform 0).1.congr (.of_forall heq), fun ξ ↦ ?_⟩
  exact (congrArg (fun f : Space → ℂ ↦ 𝓕 f ξ) (funext heq)).symm.trans (hform ξ).2


private theorem windowSpatialFourier_real_smul (c : ℝ) (b : Space → Space → ℂ)
    (l η : Space) :
    windowSpatialFourier (fun x ↦ c • b x) l η = c • windowSpatialFourier b l η :=
  fourier_real_smul c (fun x ↦ b x η) l

private theorem weyl_window_real_smul (c : ℝ) (b : Space → Space → ℂ)
    (u : Space → ℂ) (ξ : Space) :
    weylFourierOp volume (windowSpatialFourier (fun x ↦ c • b x)) u ξ =
      c • weylFourierOp volume (windowSpatialFourier b) u ξ := by
  simp only [weylFourierOp, windowSpatialFourier_real_smul, smul_mul_assoc, integral_smul]

private theorem weyl_window_sub {b d : Space → Space → ℂ} {u : Space → ℂ}
    (hb : ∀ η, Integrable (fun x ↦ b x η))
    (hd : ∀ η, Integrable (fun x ↦ d x η))
    (ξ : Space)
    (hi : Integrable (fun z ↦ windowSpatialFourier b z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)))
    (hj : Integrable (fun z ↦ windowSpatialFourier d z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z))) :
    weylFourierOp volume (windowSpatialFourier (fun x η ↦ b x η - d x η)) u ξ =
      weylFourierOp volume (windowSpatialFourier b) u ξ -
        weylFourierOp volume (windowSpatialFourier d) u ξ := by
  simp only [weylFourierOp, windowSpatialFourier, fourier_sub_integrable (hb _) (hd _), sub_mul]
  exact integral_sub hi hj

/-- The untruncated activated midpoint test pair is the field–velocity Weyl
pair with the differentiated symbol and the differentiated activation
included in its velocity symbol. -/
theorem physicalLevelCutoffPair_untruncated_eq_weyl
    {H : ℝ → ℝ} {p : KS → ℝ} {w : ST → ℝ} (A : ℝ) (a : ℝ)
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (ext extDot : Space → ℂ) :
    let θ := fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)
    let pDot := levelMidpointTimeDerivative p
    let b := fun z η ↦ (p ((a, z), η) : ℂ) - ext η
    let d := fun z η ↦ (pDot ((a, z), η) : ℂ) - extDot η
    let wDot := physicalLevelTimeDerivative w
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let uDot := fun ξ ↦ weightedLevelTestFourier wDot (a, ξ)
    LevelMidpointFourierData ext b → LevelMidpointFourierData extDot d →
    Integrable u → Integrable uDot →
    (∀ η, Integrable (fun x ↦ b x η)) → (∀ η, Integrable (fun x ↦ d x η)) →
    (∀ ξ, Integrable (fun z ↦ windowSpatialFourier b z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z))) →
    (∀ ξ, Integrable (fun z ↦ windowSpatialFourier d z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z))) →
    let v₀ := physicalLevelLocalizedTest A (physicalLevelWeylKernel (fun _ ↦ 1) p) w
    let m := fun ξ ↦ θ a • (1 - ext ξ)
    let mDot := fun ξ ↦ deriv θ a • (1 - ext ξ) - θ a • extDot ξ
    let B := fun z ↦ -θ a • b z
    let BDot := fun z ↦ -deriv θ a • b z - θ a • d z
    (fun ξ ↦ physicalLevelCutoffPair H v₀ (a, ξ)) =
      levelWeylCutoffPair (H a) m mDot B BDot u uDot := by
  intro θ pDot b d wDot u uDot hb hd hu huDot hb₁ hd₁ hbi hdi v₀ m mDot B BDot
  have hpDot : ContDiff ℝ ∞ pDot := contDiff_levelMidpointTimeDerivative hp
  have hsDot (b : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ t in 𝓝 b, ∀ x ξ : Space, ξ ∉ F → pDot ((t, x), ξ) = 0 := by
    obtain ⟨F, hF, hFb⟩ := hs b
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support hFb⟩
  have hdEven (z : ST) (ξ : Space) : pDot (z, -ξ) = pDot (z, ξ) :=
    congrArg (fun f : ℝ → ℝ ↦ deriv f z.1) (funext fun t ↦ hEven (t, z.2) ξ)
  have hk := contDiff_physicalLevelWeylKernel (χ := fun _ ↦ 1) contDiff_const hp hs
  have hkDot := contDiff_physicalLevelWeylKernel (χ := fun _ ↦ 1) contDiff_const hpDot hsDot
  have hiP := integrable_physicalLevelWeyl_slice hp.continuous hs
  have hiD := integrable_physicalLevelWeyl_slice hpDot.continuous hsDot
  obtain ⟨hwDot, hwDotS⟩ := physicalLevelTimeDerivative_test hw
  have hwdc := hwc.of_isClosed_subset (isClosed_tsupport _) hwDotS
  obtain ⟨hLow, hLowF⟩ := physicalLevel_untruncated_kernelTest_fourier hk.continuous hiP hEven
    hw.continuous hwc hb hu
  obtain ⟨hLowV, hLowVF⟩ := physicalLevel_untruncated_kernelTest_fourier hk.continuous hiP hEven
    hwDot.continuous hwdc hb huDot
  obtain ⟨hDot, hDotF⟩ := physicalLevel_untruncated_kernelTest_fourier hkDot.continuous hiD hdEven
    hw.continuous hwc hd hu
  change ∀ ξ, weightedLevelTestFourier (physicalLevelKernelTest
    (physicalLevelWeylKernel (fun _ ↦ 1) p) w) (a, ξ) =
      ext ξ * u ξ + weylFourierOp volume (windowSpatialFourier b) u ξ at hLowF
  change ∀ ξ, weightedLevelTestFourier (physicalLevelKernelTest
    (physicalLevelWeylKernel (fun _ ↦ 1) p) wDot) (a, ξ) =
      ext ξ * uDot ξ + weylFourierOp volume (windowSpatialFourier b) uDot ξ at hLowVF
  change ∀ ξ, weightedLevelTestFourier (physicalLevelKernelTest
    (physicalLevelWeylKernel (fun _ ↦ 1) pDot) w) (a, ξ) =
      extDot ξ * u ξ + weylFourierOp volume (windowSpatialFourier d) u ξ at hDotF
  let W := fun x ↦ (w (a, x) : ℂ)
  let V := fun x ↦ (wDot (a, x) : ℂ)
  let low := fun x ↦ (physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) w (a, x) : ℂ)
  let lowV := fun x ↦ (physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) wDot (a, x) : ℂ)
  let lowDot := fun x ↦
    (physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) pDot) w (a, x) : ℂ)
  have hW : Integrable W := physical_level_slice_integrable hw hwc a
  have hV : Integrable V := physical_level_slice_integrable hwDot hwdc a
  have h₁ : (fun x ↦ (v₀ (a, x) : ℂ)) = θ a • (W - low) := by
    funext x
    simp only [v₀, physicalLevelLocalizedTest, θ, Pi.smul_apply, Pi.sub_apply, W, low,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.real_smul]
  have h₂ : (fun x ↦ (physicalLevelTimeDerivative v₀ (a, x) : ℂ)) =
      deriv θ a • (W - low) + θ a • (V - lowV - lowDot) := by
    funext x
    rw [physicalLevelTimeDerivative_localized_weyl A contDiff_const hp hs hw hwc]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, W, low, V, lowV, lowDot, wDot, pDot, θ,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub, Complex.real_smul]
  have hform (ξ : Space) :
      weightedLevelTestFourier v₀ (a, ξ) = levelWeylCutoff m B u ξ := by
    change 𝓕 (fun x ↦ (v₀ (a, x) : ℂ)) ξ = _
    rw [h₁, fourier_real_smul, show W - low = (fun x ↦ W x - low x) from rfl,
      fourier_sub_integrable hW hLow]
    change θ a • (u ξ - weightedLevelTestFourier _ (a, ξ)) = _
    rw [hLowF]
    simp only [levelWeylCutoff, B, m, weyl_window_real_smul, Complex.real_smul, Complex.ofReal_neg]
    ring
  have hformDot (ξ : Space) :
      weightedLevelTestFourier (physicalLevelTimeDerivative v₀) (a, ξ) =
        levelWeylCutoff m B uDot ξ + levelWeylCutoff mDot BDot u ξ := by
    change 𝓕 (fun x ↦ (physicalLevelTimeDerivative v₀ (a, x) : ℂ)) ξ = _
    rw [h₂, fourier_add_integrable ((hW.sub hLow).smul _) (((hV.sub hLowV).sub hDot).smul _),
      fourier_real_smul, fourier_real_smul,
      show W - low = (fun x ↦ W x - low x) from rfl,
      show V - lowV - lowDot = (fun x ↦ (V - lowV) x - lowDot x) from rfl,
      fourier_sub_integrable hW hLow, fourier_sub_integrable (hV.sub hLowV) hDot,
      show V - lowV = (fun x ↦ V x - lowV x) from rfl,
      fourier_sub_integrable hV hLowV]
    change deriv θ a • (u ξ - weightedLevelTestFourier _ (a, ξ)) +
      θ a • (uDot ξ - weightedLevelTestFourier _ (a, ξ) -
        weightedLevelTestFourier _ (a, ξ)) = _
    rw [hLowF, hLowVF, hDotF]
    have hbi' : Integrable (fun z ↦ windowSpatialFourier (fun x ↦ -deriv θ a • b x)
        z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) := by
      simp only [windowSpatialFourier_real_smul, smul_mul_assoc]
      exact (hbi ξ).smul (-deriv θ a)
    have hdi' : Integrable (fun z ↦ windowSpatialFourier (fun x ↦ θ a • d x)
        z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) := by
      simp only [windowSpatialFourier_real_smul, smul_mul_assoc]
      exact (hdi ξ).smul (θ a)
    have hab (η : Space) : Integrable (fun x ↦ -deriv θ a • b x η) := (hb₁ η).smul (-deriv θ a)
    have had (η : Space) : Integrable (fun x ↦ θ a • d x η) := (hd₁ η).smul (θ a)
    have hsub := weyl_window_sub hab had ξ hbi' hdi'
    change weylFourierOp volume (windowSpatialFourier BDot) u ξ =
      weylFourierOp volume (windowSpatialFourier (fun x ↦ -deriv θ a • b x)) u ξ -
        weylFourierOp volume (windowSpatialFourier (fun x ↦ θ a • d x)) u ξ at hsub
    simp only [levelWeylCutoff, m, mDot, hsub, B, weyl_window_real_smul,
      Complex.real_smul, Complex.ofReal_neg]
    ring
  funext ξ
  simp only [physicalLevelCutoffPair, levelWeylCutoffPair, hform ξ, hformDot ξ]


/-- Support and frequency seminorms of the symbol in the scaled covector. -/
structure LevelScaledFrequencyBounds (S : Set Space) (H B a : ℝ) (d : ℕ) (p : KS → ℝ) : Prop where
  support : ∀ z, tsupport (fun ξ ↦ (p ((a, z), H⁻¹ • ξ) : ℂ)) ⊆ S
  jet : ∀ k ≤ 2 * d, ∀ z ξ,
    ‖iteratedFDeriv ℝ k (fun η ↦ (p ((a, z), H⁻¹ • η) : ℂ)) ξ‖ ≤ B

/-- Frequency seminorms of the original and differentiated symbols control
the full activation-dependent Fourier truncation pair. -/
theorem physical_level_fourier_truncation_pair_memLp
    {S : Set Space} (hS : IsCompact S) {r H B a θ θDot : ℝ} {m d : ℕ}
    (hr : 0 < r) (hH : 0 < H) (hH₁ : H ≤ 1) (hB : 0 ≤ B) (hm : m + 8 ≤ 2 * d)
    (hθ : θ ∈ Icc (0 : ℝ) 1) {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (hEven : ∀ z, Function.Even (fun ξ ↦ p (z, ξ)))
    (hjet : LevelScaledFrequencyBounds S H B a d p)
    (hjetDot : LevelScaledFrequencyBounds S H B a d (levelMidpointTimeDerivative p))
    {u uDot : Space → ℂ} (hu : Measurable u) (huDot : Measurable uDot)
    (hu₁ : Integrable u) (huDot₁ : Integrable uDot)
    (hu₂ : MemLp u 2 volume) (huDot₂ : MemLp uDot 2 volume) :
    let pDot := levelMidpointTimeDerivative p
    let e := physicalLevelTruncationPair r p a θ θDot u uDot
    let D := (2 + |θDot|) *
      (compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant)
    Integrable (physicalLevelTruncationError r p a u) ∧
    Integrable (physicalLevelTruncationError r p a uDot) ∧
    Integrable (physicalLevelTruncationError r pDot a u) ∧
    0 ≤ D ∧ MemLp e.1 2 volume ∧ MemLp e.2 2 volume ∧
    norm₂ e.1 + norm₂ e.2 ≤ D * H ^ m * (norm₂ u + norm₂ uDot) := by
  intro pDot e D
  let α := compactFourierDecayConstant d S * B * (min (r / 2) 1)⁻¹ ^ (m + 3) * weylMomentConstant
  have hα : 0 ≤ α := by
    have hmoment : 0 ≤ weylMomentConstant :=
      integral_nonneg fun x ↦ zpow_nonneg (japaneseBracket_pos x).le _
    unfold α compactFourierDecayConstant
    positivity
  have hpDot : ContDiff ℝ ∞ pDot := contDiff_levelMidpointTimeDerivative hp
  have hsDot (t : ℝ) : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ s in 𝓝 t, ∀ x ξ : Space, ξ ∉ F → pDot ((s, x), ξ) = 0 := by
    obtain ⟨F, hF, hFt⟩ := hs t
    exact ⟨F, hF, levelMidpointTimeDerivative_local_support hFt⟩
  have hEvenDot (z : ST) (ξ : Space) : pDot (z, -ξ) = pDot (z, ξ) :=
    congrArg (fun f : ℝ → ℝ ↦ deriv f z.1) (funext fun t ↦ hEven (t, z.2) ξ)
  have htrunc {P : KS → ℝ} (hP : ContDiff ℝ ∞ P)
      (hPS : ∀ t, ∃ F : Set Space, IsCompact F ∧
        ∀ᶠ s in 𝓝 t, ∀ x ξ : Space, ξ ∉ F → P ((s, x), ξ) = 0)
      (hPEven : ∀ z, Function.Even (fun ξ ↦ P (z, ξ)))
      (hJ : LevelScaledFrequencyBounds S H B a d P)
      {f : Space → ℂ} (hf : Measurable f) (hf₁ : Integrable f) (hf₂ : MemLp f 2 volume) :
      let q := physicalLevelTruncationError r P a f
      Integrable q ∧ MemLp (𝓕 q) 2 volume ∧ norm₂ (𝓕 q) ≤ α * H ^ m * norm₂ f :=
    physical_level_fourier_truncation_bound hS hr hH hH₁ hB hP.continuous.measurable
      (integrable_physicalLevelWeyl_slice hP.continuous hPS) hPEven hm a hf hf₁ hf₂
      (fun z ↦ (Complex.ofRealCLM.contDiff.comp
        (hP.comp (contDiff_const.prodMk (contDiff_id.const_smul H⁻¹)))).of_le
          (WithTop.coe_le_coe.mpr (le_top : ((2 * d : ℕ) : WithTop ℕ) ≤ ⊤)))
      hJ.support hJ.jet
  obtain ⟨he, he₂, heN⟩ := htrunc hp hs hEven hjet hu hu₁ hu₂
  obtain ⟨hf, hf₂, hfN⟩ := htrunc hp hs hEven hjet huDot huDot₁ huDot₂
  obtain ⟨hg, hg₂, hgN⟩ := htrunc hpDot hsDot hEvenDot hjetDot hu hu₁ hu₂
  obtain ⟨heM, hfM, hpairN⟩ :=
    physical_level_truncation_pair_bound hθ (mul_nonneg hα (pow_nonneg hH.le _))
      he₂ hf₂ hg₂ heN hfN hgN
  refine ⟨he, hf, hg, mul_nonneg (by positivity) hα, heM, hfM, hpairN.trans_eq ?_⟩
  change (2 + |θDot|) * (α * H ^ m) * (norm₂ u + norm₂ uDot) =
    (2 + |θDot|) * α * H ^ m * (norm₂ u + norm₂ uDot)
  ring


/-- The positive-level bad-output estimate for an actual activated and
properly supported midpoint test. The only symbol estimates assumed are
the spatial Weyl bounds and the scaled frequency seminorms. -/
theorem physical_level_bad_output_supported
    {n i : ℕ} {K : ℕ → ℝ} {C : ℝ}
    {Sfreq S : Set Space} (hS : IsCompact S) (hSfreq : IsCompact Sfreq)
    (hK : Monotone K) (hiK : 0 < K i) (hC : 2 ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {j : ℕ} {Δ : ℕ → ℝ} {F₀ B E r A a : ℝ}
      {H : ℝ → ℝ} {p : KS → ℝ} {w : ST → ℝ}
      (ext extDot : Space → ℂ),
    let θ := fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)
    let pDot := levelMidpointTimeDerivative p
    let b := fun z η ↦ (p ((a, z), η) : ℂ) - ext η
    let d := fun z η ↦ (pDot ((a, z), η) : ℂ) - extDot η
    let wDot := physicalLevelTimeDerivative w
    let W := fun x ↦ (w (a, x) : ℂ)
    let V := fun x ↦ (wDot (a, x) : ℂ)
    let u := 𝓕 W
    let uDot := 𝓕 V
    let v := physicalLevelLocalizedTest A (physicalLevelWeylKernel (levelMidpointDiagonal r) p) w
    let J := Finset.Icc 1 n
    let h := H a
    let D := (2 + |deriv θ a|) *
      (compactFourierDecayConstant (n + 11) Sfreq * E *
        (min (r / 2) 1)⁻¹ ^ (n + 6 + 3) * weylMomentConstant)
    0 < h → h ≤ Real.exp (-1) → 0 < r → 0 ≤ B → 0 ≤ E → j ≤ n → j ≤ i →
    (∀ l, 0 ≤ Δ l) → (∀ l ∈ J, Δ l ≤ Real.log h⁻¹ / 32) →
    ContDiff ℝ ∞ p →
    (∀ t, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ s in 𝓝 t, ∀ x ξ : Space, ξ ∉ F → p ((s, x), ξ) = 0) →
    (∀ z, Function.Even (fun ξ ↦ p (z, ξ))) →
    ContDiff ℝ ∞ w → HasCompactSupport w →
    LevelMidpointFourierData ext b → LevelMidpointFourierData extDot d →
    Integrable u → Integrable uDot → Measurable u → Measurable uDot →
    (∀ η, Integrable (fun x ↦ b x η)) → (∀ η, Integrable (fun x ↦ d x η)) →
    (∀ ξ, Integrable (fun z ↦ windowSpatialFourier b z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z))) →
    (∀ ξ, Integrable (fun z ↦ windowSpatialFourier d z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z))) →
    LevelScaledFrequencyBounds Sfreq h E a (n + 11) p →
    LevelScaledFrequencyBounds Sfreq h E a (n + 11) pDot →
    LevelWeylSymbolBounds S h (K i) C B (n + 11)
      (fun ξ ↦ θ a • (1 - ext ξ)) (fun z ↦ -θ a • b z) →
    LevelWeylSymbolBounds S h (K i) C B (n + 11)
      (fun ξ ↦ deriv θ a • (1 - ext ξ) - θ a • extDot ξ)
      (fun z ↦ -deriv θ a • b z - θ a • d z) →
    MemLp W 2 volume → MemLp V 2 volume →
    Integrable (fun x ↦ (v (a, x) : ℂ)) →
    Integrable (fun x ↦ (physicalLevelTimeDerivative v (a, x) : ℂ)) →
    ∀ U : Space → ℂ,
    MemLp (fun ξ ↦ annularTailPlus J K Δ F₀ C h ξ • (japaneseBracket ξ • u ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity J K Δ F₀ C h ξ • uDot ξ) 2 volume →
    MemLp (fun ξ ↦ annularTailMinus J K Δ F₀ C h ξ • U ξ) 2 volume →
    let q := fun ξ ↦ physicalLevelCutoffPair H v (a, ξ)
    let bad := levelBadOutput (Real.log h⁻¹) (F₀ + ∑ l ∈ Finset.Icc 1 j, Δ l)
      (fun ξ ↦ Real.log (thresholdWeightPlus J K Δ F₀ C h (japaneseBracket ξ))) q
    MemLp bad 2 volume ∧ norm₂ bad ≤
      (M * B + 2 * D * max 1 (K j / C)) * h ^ 3 *
        (annularTailX J K Δ F₀ C h u uDot + annularTailY J K Δ F₀ C h U) := by
  obtain ⟨M, hM, hmain⟩ := physical_level_bad_output_single (n := n) hS hK hiK hC
  refine ⟨M, hM, ?_⟩
  intro j Δ F₀ B E r A a H p w ext extDot θ pDot b d wDot W V u uDot v J h D
    hh hsmall hr hB hE hj hji hΔ hcap hp hs hEven hw hwc hb hd hu huDot huM huDotM
    hb₁ hd₁ hbi hdi hjp hjd hW hWD hW₂ hV₂ hv hvDot U hu₂ huDot₂ hU₂ q bad
  have hsmall₁ := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hwDot := physicalLevelTimeDerivative_test hw
  have hwdc := hwc.of_isClosed_subset (isClosed_tsupport _) hwDot.2
  have h₁ : Integrable W := physical_level_slice_integrable hw hwc a
  have h₂ : Integrable V := physical_level_slice_integrable hwDot.1 hwdc a
  have hWM : Continuous W := Complex.continuous_ofReal.comp
    (hw.continuous.comp (continuous_const.prodMk continuous_id))
  have hVM : Continuous V := Complex.continuous_ofReal.comp
    (hwDot.1.continuous.comp (continuous_const.prodMk continuous_id))
  have hθ : θ a ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  obtain ⟨he, hf, hg, hD, heM, hfM, hpairN⟩ :=
    physical_level_fourier_truncation_pair_memLp hSfreq hr hh hsmall₁ hE
      (m := n + 6) (θDot := deriv θ a) (by omega) hθ hp hs hEven hjp hjd
      hWM.measurable hVM.measurable h₁ h₂ hW₂ hV₂
  have hmass : norm₂ W + norm₂ V ≤ annularTailMass u uDot U := by
    change lpNorm W 2 volume + lpNorm V 2 volume ≤ _
    have hNW : lpNorm u 2 volume = lpNorm W 2 volume :=
      (memLp_fourier_and_lpNorm_eq h₁ hW₂).2
    have hNV : lpNorm uDot 2 volume = lpNorm V 2 volume :=
      (memLp_fourier_and_lpNorm_eq h₂ hV₂).2
    rw [← hNW, ← hNV]
    obtain ⟨huW, _, _, _⟩ := annular_tail_reweight 3 hh hsmall le_rfl hcap hu₂ huDot₂ hU₂
    have hpt (ξ : Space) : ‖u ξ‖ ≤ ‖japaneseBracket ξ • u ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ)
    have hNu := lpNorm_mono_real huW.norm hpt
    rw [lpNorm_norm huW.aestronglyMeasurable] at hNu
    unfold annularTailMass
    exact (add_le_add hNu le_rfl).trans (le_add_of_nonneg_right lpNorm_nonneg)
  have hErr := hpairN.trans (mul_le_mul_of_nonneg_left hmass
    (mul_nonneg hD (pow_nonneg hh.le (n + 6))))
  have hq := physicalLevelCutoffPair_eq_untruncated_add (H := H) A hp hs hw hwc a hv hvDot he hf hg
  rw [physicalLevelCutoffPair_untruncated_eq_weyl A a hp hs hEven hw hwc ext extDot hb hd
    hu huDot hb₁ hd₁ hbi hdi] at hq
  obtain ⟨hm₁, hn₁⟩ := hmain hh hsmall hB hj hji hΔ hcap hW hWD huM huDotM hu₂ huDot₂ hU₂
  obtain ⟨hm₂, hn₂⟩ := level_bad_output_truncation_reweight hh hsmall hD hj hK
    (zero_lt_two.trans_le hC) hΔ hcap hu₂ huDot₂ hU₂ heM hfM hErr
  dsimp only [bad, q]
  rw [hq, levelBadOutput_add_pair]
  refine ⟨hm₁.add hm₂, (lpNorm_add_le hm₁ (by norm_num)).trans ?_⟩
  exact (add_le_add hn₁ hn₂).trans_eq (by ring)


/-- At a fixed time the bad-output multiplier in the weighted inverse is
exactly the one in the finite-stage Fourier estimate, with one-based labels. -/
theorem levelBadOutput_schedule_eq_stage
    {A t K : ℕ → ℝ} {h δ γ C a : ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (j : ℕ) (q : Space → WithLp 2 (ℂ × ℂ)) :
    let H := sourceScheduleScale h δ a
    let K' := fun l ↦ K (l - 1)
    let Δ := fun l ↦ smoothStageIncrement A t δ (l - 1) a
    let J := Finset.Icc 1 (delayedLevelCount A hstart a)
    levelBadOutput (levelDelayLog h δ a) (smoothLevel γ (δ / 32) A t j a)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hstart t K γ h δ C⁻¹ (a, ξ))) q =
    levelBadOutput (Real.log H⁻¹) (γ * a + ∑ l ∈ Finset.Icc 1 j, Δ l)
      (fun ξ ↦ Real.log (thresholdWeightPlus J K' Δ (γ * a) C H (japaneseBracket ξ))) q := by
  intro H K' Δ J
  simp only [smoothLevel_eq_sum_stageIncrements, weightedLevelFrequencyWeight_eq_stage ht hgap hstart,
    thresholdWeightPlus, levelDelayLog, H, K', Δ, J]


/-- The activation derivative has a uniform bound for stage times at least
one. The actual bound retains the reciprocal square root of the stage time. -/
theorem exists_abs_deriv_level_activation_ramp_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (A a : ℝ), 0 < A →
      |deriv (fun t ↦ Real.smoothTransition ((t - (A - Real.sqrt A)) / Real.sqrt A)) a| ≤
        M / Real.sqrt A := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := hs.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hbound (x : ℝ) : ‖deriv Real.smoothTransition x‖ ≤ max 0 M := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hM x hx).trans (le_max_right _ _)
    · have hzero : deriv Real.smoothTransition x = 0 := by
        rw [mem_Icc] at hx
        rcases not_and_or.mp hx with hl | hr
        · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ ↦ 0) :=
            (gt_mem_nhds (lt_of_not_ge hl)).mono fun y hy ↦
              Real.smoothTransition.zero_of_nonpos hy.le
          exact he.deriv_eq.trans (deriv_const x 0)
        · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ ↦ 1) :=
            (lt_mem_nhds (lt_of_not_ge hr)).mono fun y hy ↦
              Real.smoothTransition.one_of_one_le hy.le
          exact he.deriv_eq.trans (deriv_const x 1)
      rw [hzero, norm_zero]
      exact le_max_left _ _
  refine ⟨max 0 M, le_max_left _ _, fun A a hA ↦ ?_⟩
  let f := fun t ↦ (t - (A - Real.sqrt A)) / Real.sqrt A
  have hf : HasDerivAt f (1 / Real.sqrt A) a :=
    ((hasDerivAt_id a).sub_const _).div_const _
  change |deriv (Real.smoothTransition ∘ f) a| ≤ _
  rw [((hs.differentiable (by simp) (f a)).hasDerivAt.comp a hf).deriv,
    abs_mul, abs_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))]
  simp only [div_eq_mul_inv, one_mul]
  exact mul_le_mul_of_nonneg_right (hbound (f a)) (inv_nonneg.mpr (Real.sqrt_pos.mpr hA).le)

end NLW
