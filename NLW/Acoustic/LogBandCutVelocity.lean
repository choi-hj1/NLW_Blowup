module

public import NLW.Acoustic.GraphBasicStationarity
public import NLW.Scalar.LevelRampLowInput
public import NLW.Scalar.PositiveFrequencySystem

import all NLW.Scalar.LevelRampLowInput
import all NLW.Scalar.LevelCutoffOperatorBounds
import all NLW.Scalar.LevelMidpointKernel
import all NLW.Scalar.LevelRampSpacetime
import NLW.Scalar.NonproductSource
import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedMixedRows

/-! # Saturated velocity estimates for logarithmic-band cutoffs -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "N₂" => fun (u : Space → ℂ) ↦ lpNorm u 2 volume

private theorem cutVelocity_parts {H : ℝ} (hH : 0 < H)
    {v : Space → ℂ} (hv : Measurable v)
    (hs : MemLp (fun ξ ↦ carrierR H ξ • v ξ) 2 volume) :
    let l := levelTimeLowInput H v
    let u := levelTimeHighInput H v
    let E := N₂ (fun ξ ↦ carrierR H ξ • v ξ)
    Measurable l ∧ Measurable u ∧ MemLp l 2 volume ∧ MemLp u 2 volume ∧
      H * N₂ l ≤ Real.sqrt 2 * E ∧ N₂ u ≤ Real.sqrt 2 * E := by
  intro l u E
  let s : Set Space := {ξ | H * japaneseBracket ξ < 1}
  have hm : MeasurableSet s := measurableSet_lt
    (lipschitzWith_japaneseBracket.continuous.measurable.const_mul H) measurable_const
  have he : u = sᶜ.indicator v := by
    funext ξ
    simp only [u, levelTimeHighInput, s, compl_ofPred, not_lt]
  have hl : Measurable l := hv.indicator hm
  have hu : Measurable u := he ▸ hv.indicator hm.compl
  let F := fun ξ ↦ carrierR H ξ • v ξ
  have hF := hs.const_smul (Real.sqrt 2)
  have hb (ξ : Space) : min 1 (H * japaneseBracket ξ) * ‖v ξ‖ ≤ ‖(Real.sqrt 2 • F) ξ‖ := by
    change _ ≤ ‖Real.sqrt 2 • (carrierR H ξ • v ξ)‖
    have hr : 0 ≤ carrierR H ξ := mul_nonneg hH.le (carrierQ_pos_le_bracket H ξ).1.le
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg hr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (carrierR_compare hH.le ξ).1 (norm_nonneg _)
  have hlb (ξ : Space) : ‖(H • l) ξ‖ ≤ ‖(Real.sqrt 2 • F) ξ‖ := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hH.le]
    by_cases hξ : ξ ∈ s
    · rw [show l ξ = v ξ from indicator_of_mem hξ _]
      have h := hb ξ
      rw [min_eq_right (le_of_lt hξ)] at h
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH.le
        (one_le_japaneseBracket ξ)) (norm_nonneg _)).trans h
    · rw [show l ξ = 0 from indicator_of_notMem hξ _, norm_zero, mul_zero]
      exact norm_nonneg _
  have hub (ξ : Space) : ‖u ξ‖ ≤ ‖(Real.sqrt 2 • F) ξ‖ := by
    by_cases hξ : ξ ∈ s
    · rw [he, indicator_of_notMem (show ξ ∉ sᶜ from fun h ↦ h hξ), norm_zero]
      exact norm_nonneg _
    · have hh : 1 ≤ H * japaneseBracket ξ := le_of_not_gt hξ
      rw [he, indicator_of_mem (show ξ ∈ sᶜ from hξ)]
      simpa only [min_eq_left hh, one_mul] using hb ξ
  have hL := hF.of_le (hl.const_smul H).aestronglyMeasurable (.of_forall hlb)
  have hLm : MemLp l 2 volume := by
    simpa only [smul_smul, inv_mul_cancel₀ hH.ne', one_smul] using hL.const_smul H⁻¹
  have hLn := lpNorm_mono_real hF.norm hlb
  have hUn := lpNorm_mono_real hF.norm hub
  rw [lpNorm_norm hF.aestronglyMeasurable, lpNorm_const_smul (c := Real.sqrt 2), coe_nnNorm,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hLn hUn
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hH.le] at hLn
  exact ⟨hl, hu, hLm, hF.of_le hu.aestronglyMeasurable (.of_forall hub), hLn, hUn⟩

private theorem cutVelocity_integrable_kernel_inv {k : ST × Space → ℝ} (hk : Continuous k)
    {a H C : ℝ} (hH : 0 < H) {x : Space}
    (hb : ∀ y, ‖k ((a, x), y)‖ ≤ C * (H ^ 3)⁻¹ *
      japaneseBracket (H⁻¹ • (x - y)) ^ (-4 : ℤ))
    {v : Space → ℂ} (hv : Integrable v) :
    Integrable (fun y ↦ (k ((a, x), y) : ℂ) * 𝓕⁻ v y) := by
  have hc : Continuous (𝓕⁻ v) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hv)]
    exact (Real.Lp.fourierTransformInv _).continuous
  have hkc : Continuous (fun y ↦ (k ((a, x), y) : ℂ)) :=
    Complex.continuous_ofReal.comp (hk.comp (continuous_const.prodMk continuous_id))
  have hi := ((integrable_japaneseBracket_neg_four.comp_smul
    (inv_ne_zero hH.ne')).comp_sub_left x).const_mul (C * (H ^ 3)⁻¹)
  refine (hi.mul_const (∫ ξ, ‖v ξ‖)).mono' (hkc.mul hc).aestronglyMeasurable (.of_forall fun y ↦ ?_)
  have hn : ‖𝓕⁻ v y‖ ≤ ∫ ξ, ‖v ξ‖ := by
    rw [Real.fourierInv_eq]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun _ ↦ Circle.norm_smul _ _))
  rw [norm_mul, Complex.norm_real]
  exact mul_le_mul (hb y) hn (norm_nonneg _) ((norm_nonneg _).trans (hb y))

/-- For the bound of `Π₁ D w` in Lemma 8.8: the properly supported midpoint cutoff on an inverse
Fourier velocity slice is controlled by the saturated velocity. The only low-frequency loss is an
explicit scale factor, absorbed by saturation. -/
theorem exists_levelMidpoint_cut_velocity_slice_le
    {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {K C r lo hi c D B : ℝ} (hK : 0 < K) (hC : 1 ≤ C) (hgap : 1 ≤ K / (2 * C))
    (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ M ≥ (0 : ℝ), ∀ {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ},
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      ∀ a, H a ≤ 1 → |deriv H a / H a| ≤ D →
      (∀ i j x, |g i j (a, x)| ≤ D) →
      (∀ i j x, |deriv (fun t ↦ g i j (t, x)) a| ≤ D) →
      ∀ {ext : Space → ℂ},
      let p := physicalLevelMetricComplement H g lo hi
      LevelRampLowInputSymbolData S Sξ (H a) K C B a 1 9 p ext →
      ∀ {v : Space → ℂ}, Measurable v → Integrable v →
      MemLp (fun ξ ↦ carrierR (H a) ξ • v ξ) 2 volume →
      let Qv := levelMidpointHighCutoffSlice r H g lo hi a (𝓕⁻ v)
      MemLp Qv 2 volume ∧ N₂ Qv ≤ M * N₂ (fun ξ ↦ carrierR (H a) ξ • v ξ) := by
  obtain ⟨A, hA, hlow⟩ := physical_level_low_slice_bound (m := 1) (d := 9)
    hS hSξ hK hC hgap hr (by decide)
  obtain ⟨G, hG, hhigh⟩ := exists_levelMidpoint_slice_bounds hlo hhi hc hD
  obtain ⟨J, _, hdecay⟩ := exists_levelMidpoint_kernel_decay hlo hhi hc hD
  refine ⟨(A * B + G) * Real.sqrt 2, by positivity, ?_⟩
  intro H g hH hHp hg hell a hH₁ hlog hg₀ hg₁ ext p hData
    v hv hv₁ hvS Qv
  obtain ⟨W, hW, hWb⟩ := hData.inverse_majorant
  have hp := contDiff_physicalLevelMetricComplement hH hg lo hi
  have hpi := integrable_physicalLevelWeyl_slice hp.continuous
    (physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi)
  let l := levelTimeLowInput (H a) v
  let u := levelTimeHighInput (H a) v
  let Q := levelMidpointHighCutoffSlice r H g lo hi a
  obtain ⟨hl, hu, hl₂, hu₂, hlN, huN⟩ := cutVelocity_parts (hHp a) hv hvS
  have hll : levelTimeLowInput (H a) l = l := by
    funext ξ
    by_cases h : H a * japaneseBracket ξ < 1 <;> simp [l, levelTimeLowInput, h]
  obtain ⟨hQl, hQlN, _⟩ := hlow (κ := 1) (hHp a) hH₁ hB hp hpi
    (physicalLevelMetricComplement_even H g lo hi) hData.spatial
    hData.frequency hData.fourier hW hWb hData.inverse_continuous hl hl₂
  have hcut : (fun x ↦ (1 : ℝ) • 𝓕⁻ (levelTimeLowInput (H a) l) x - ∫ y,
      (physicalLevelWeylKernel (levelMidpointDiagonal r) p ((a, x), y) : ℂ) *
        𝓕⁻ (levelTimeLowInput (H a) l) y) = Q (𝓕⁻ l) := by
    simp only [hll, one_smul, Q, p]
    rfl
  have hQl' : MemLp (Q (𝓕⁻ l)) 2 volume := hcut ▸ hQl
  have hlowN : N₂ (Q (𝓕⁻ l)) ≤ A * B * (H a * N₂ l) := by
    rw [← hcut, ← mul_assoc]
    simpa only [pow_one] using hQlN
  have hli : Integrable l := hv₁.indicator (measurableSet_lt
    (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable) measurable_const)
  have hui : Integrable u := hv₁.indicator (measurableSet_le measurable_const
    (measurable_const.mul lipschitzWith_japaneseBracket.continuous.measurable))
  obtain ⟨hui₂, huiN⟩ := inverse_memLp_and_lpNorm_eq hui hu₂
  have huiM : Measurable (𝓕⁻ u) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hui)]
    exact (Real.Lp.fourierTransformInv _).continuous.measurable
  obtain ⟨hQu, hQuN, _⟩ := hhigh r H g hH hHp hg hell a hlog hg₀ hg₁ huiM hui₂
  rw [huiN] at hQuN
  have hsplit : Qv = Q (𝓕⁻ l) + Q (𝓕⁻ u) := by
    have hk := (contDiff_levelMidpointLowKernel (r := r) hH hHp hg hc hell hlo hhi).continuous
    have hker x y := (hdecay r H g hH hHp hg hell a hlog hg₀ hg₁ x y).1
    have hsum : 𝓕⁻ l + 𝓕⁻ u = 𝓕⁻ v := inverse_fourier_levelTimeLowInput_add_highInput hv₁
    change Q (𝓕⁻ v) = _
    rw [← hsum]
    funext x
    simp only [Q, levelMidpointHighCutoffSlice, Pi.add_apply, mul_add]
    rw [integral_add (cutVelocity_integrable_kernel_inv hk (hHp a) (hker x) hli)
      (cutVelocity_integrable_kernel_inv hk (hHp a) (hker x) hui)]
    abel
  rw [hsplit]
  refine ⟨hQl'.add hQu, (lpNorm_add_le hQl' (by norm_num)).trans ?_⟩
  calc
    _ ≤ A * B * (H a * N₂ l) + G * N₂ u := add_le_add hlowN hQuN
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left hlN (mul_nonneg hA hB))
      (mul_le_mul_of_nonneg_left huN (zero_le_one.trans hG))).trans_eq (by ring)

private theorem cutVelocity_ofReal_slice {f : Space → ℝ} (hf : Measurable f)
    (hm : MemLp (fun x ↦ (f x : ℂ)) 2 volume) :
    MemLp f 2 volume ∧ N₂ (fun x ↦ (f x : ℂ)) = lpNorm f 2 volume := by
  have hreal : MemLp f 2 volume := hm.congr_norm hf.aestronglyMeasurable
    (.of_forall fun _ ↦ Complex.norm_real _)
  refine ⟨hreal, ?_⟩
  dsimp only
  rw [← lpNorm_norm hm.aestronglyMeasurable, ← lpNorm_norm hreal.aestronglyMeasurable]
  exact congrArg (fun f : Space → ℝ ↦ lpNorm f 2 volume) (funext fun _ ↦ Complex.norm_real _)

private theorem cutVelocity_prod_le {τ : Measure ℝ} [SFinite τ]
    {u : ST → ℂ} {v : ST → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume)) (hv : Measurable v)
    (hs : ∀ᵐ a ∂τ, MemLp (fun x ↦ v (a, x)) 2 volume ∧
      lpNorm (fun x ↦ v (a, x)) 2 volume ≤ M * N₂ (fun x ↦ u (a, x))) :
    MemLp v 2 (τ.prod volume) ∧ lpNorm v 2 (τ.prod volume) ≤ M * lpNorm u 2 (τ.prod volume) := by
  obtain ⟨_, ht, he⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hu hu₂
  let V := fun a ↦ lpNorm (fun x ↦ v (a, x)) 2 volume
  let U := fun a ↦ N₂ (fun x ↦ u (a, x))
  have hvm : AEStronglyMeasurable V τ := (measurable_lpNorm_slice (f := fun a x ↦ v (a, x)) hv 2).aestronglyMeasurable
  have hMt : MemLp (M • U) 2 τ := ht.const_smul _
  have hb : ∀ᵐ a ∂τ, ‖V a‖ ≤ ‖(M • U) a‖ := hs.mono fun a ha ↦ by
    rw [Real.norm_of_nonneg (show 0 ≤ V a from lpNorm_nonneg), Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg hM (show 0 ≤ U a from lpNorm_nonneg))]
    exact ha.2
  obtain ⟨hm, hn⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hv (hs.mono fun _ ha ↦ ha.1)
    (hMt.of_le hvm hb)
  have hle : lpNorm V 2 τ ≤ lpNorm (M • U) 2 τ :=
    ENNReal.toNNReal_mono hMt.eLpNorm_ne_top (eLpNorm_mono_ae hvm hb)
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM, he] at hle
  exact ⟨hm, hn.trans_le hle⟩

/-- For the bound of `Π₁ D w` in Lemma 8.8: the actual midpoint cutoff on the physical time
derivative of a smooth compact test uses only the saturated Fourier velocity budget. -/
theorem exists_levelMidpoint_cut_time_velocity_le
    {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {K C r lo hi c D B : ℝ} (hK : 0 < K) (hC : 1 ≤ C) (hgap : 1 ≤ K / (2 * C))
    (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ M ≥ (0 : ℝ), ∀ {τ : Measure ℝ} [SFinite τ]
      {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ},
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      (∀ᵐ a ∂τ, H a ≤ 1 ∧ |deriv H a / H a| ≤ D ∧
        (∀ i j x, |g i j (a, x)| ≤ D) ∧
        (∀ i j x, |deriv (fun t ↦ g i j (t, x)) a| ≤ D) ∧
        ∃ ext, LevelRampLowInputSymbolData S Sξ (H a) K C B a 1 9
          (physicalLevelMetricComplement H g lo hi) ext) →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      let u := fun z : ST ↦ carrierR (H z.1) z.2 •
        weightedLevelTestFourier (physicalLevelTimeDerivative w) z
      let v := levelMidpointHighCutoff r H g lo hi (physicalLevelTimeDerivative w)
      MemLp u 2 (τ.prod volume) →
      MemLp v 2 (τ.prod volume) ∧ lpNorm v 2 (τ.prod volume) ≤ M * lpNorm u 2 (τ.prod volume) ∧
      ∀ {A R N : ℝ}, 0 < R → 0 < N → N ≤ R ^ 2 →
        let f := fun z : ST ↦ (2 * deriv (levelRamp A R) z.1) * v z
        MemLp f 2 (τ.prod volume) ∧ lpNorm f 2 (τ.prod volume) ^ 2 ≤
          M / N * lpNorm u 2 (τ.prod volume) ^ 2 := by
  obtain ⟨M, hM, hs⟩ := exists_levelMidpoint_cut_velocity_slice_le hS hSξ hK hC hgap
    hr hlo hhi hc hD hB
  obtain ⟨J, hJ, hRamp⟩ := exists_lpNorm_sq_ramp_midpoint_velocity_le_inv_length
  refine ⟨M + J * M ^ 2, by positivity, ?_⟩
  intro τ _ H g w hH hHp hg hell hdata hw hwc u v hu
  let d := physicalLevelTimeDerivative w
  obtain ⟨hd, hds⟩ := physicalLevelTimeDerivative_test hw
  have hdc := hwc.of_isClosed_subset (isClosed_tsupport _) hds
  have hvm : Measurable v := (hd.sub (contDiff_physicalLevelKernelTest
    (contDiff_levelMidpointLowKernel hH hHp hg hc hell hlo hhi) hd hdc)).continuous.measurable
  have hrm : Measurable (fun z : ST ↦ carrierR (H z.1) z.2) := by
    unfold carrierR carrierQ
    have hj := lipschitzWith_japaneseBracket.continuous.measurable.comp
      (measurable_snd : Measurable (Prod.snd : ST → Space))
    have ht := hH.continuous.measurable.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
    exact ht.mul (hj.div (Real.continuous_sqrt.measurable.comp
      (measurable_const.add ((ht.mul hj).pow_const 2))))
  have hum : Measurable u := hrm.smul (measurable_weightedLevelTestFourier hd hdc)
  suffices hv : MemLp v 2 (τ.prod volume) ∧
      lpNorm v 2 (τ.prod volume) ≤ M * lpNorm u 2 (τ.prod volume) by
    refine ⟨hv.1, hv.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hJ (sq_nonneg M))) lpNorm_nonneg), ?_⟩
    intro A R N hR hN hNR
    obtain ⟨hm, hn⟩ := hRamp (A := A) hR hN hNR hv.1
    refine ⟨hm, hn.trans ?_⟩
    calc
      _ ≤ J / N * (M * lpNorm u 2 (τ.prod volume)) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hv.2 2) (div_nonneg hJ hN.le)
      _ = (J * M ^ 2) / N * lpNorm u 2 (τ.prod volume) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left hM) hN.le) (sq_nonneg _)
  apply cutVelocity_prod_le hM hum hu hvm
  filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod hum hu).1, hdata] with a ha hda
  obtain ⟨hHa, hlog, hg₀, hg₁, ext, hext⟩ := hda
  obtain ⟨hWm, hWi, _, _, _, hWinv⟩ := rampFourier_slice hd hdc a
  obtain ⟨hm, hn⟩ := hs hH hHp hg hell a hHa hlog hg₀ hg₁ hext hWm hWi ha
  rw [hWinv] at hm hn
  have eq : levelMidpointHighCutoffSlice r H g lo hi a (fun x ↦ (d (a, x) : ℂ)) =
      fun x ↦ (v (a, x) : ℂ) := by
    funext x
    simp only [v, d, levelMidpointHighCutoffSlice, levelMidpointHighCutoff, physicalLevelKernelTest,
      ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_sub]
  rw [eq] at hm hn
  obtain ⟨hreal, he⟩ := cutVelocity_ofReal_slice (hvm.comp measurable_prodMk_left) hm
  exact ⟨hreal, he ▸ hn⟩

/-- Compare (8.16): commuting the physical time derivative through the actual midpoint cutoff costs
only the displacement norm. -/
theorem exists_levelMidpoint_time_commutator_le
    {lo hi c D : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {τ : Measure ℝ} [IsFiniteMeasureOnCompacts τ]
      {r : ℝ} {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ},
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      (∀ᵐ a ∂τ, |deriv H a / H a| ≤ D ∧
        (∀ i j x, |g i j (a, x)| ≤ D) ∧
        (∀ i j x, |deriv (fun t ↦ g i j (t, x)) a| ≤ D)) →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      let Q := levelMidpointHighCutoff r H g lo hi
      let f := physicalLevelTimeDerivative (Q w) - Q (physicalLevelTimeDerivative w)
      MemLp f 2 (τ.prod volume) ∧
        lpNorm f 2 (τ.prod volume) ≤ C * lpNorm (fun z ↦ (w z : ℂ)) 2 (τ.prod volume) := by
  obtain ⟨C, hC, hs⟩ := exists_levelMidpoint_slice_bounds hlo hhi hc hD
  refine ⟨C, zero_le_one.trans hC, ?_⟩
  intro τ _ r H g w hH hHp hg hell hdata hw hwc Q f
  let k := levelMidpointLowKernel r H g lo hi
  let kt := levelMidpointTimeDerivative k
  have hk := contDiff_levelMidpointLowKernel (r := r) hH hHp hg hc hell hlo hhi
  have hf : f = -physicalLevelKernelTest kt w := by
    funext z
    rcases z with ⟨a, x⟩
    have hd := hasDerivAt_levelMidpointHighCutoff_time (r := r) hH hHp hg hc hell hlo hhi hw hwc a x
    have hq : ContDiff ℝ ∞ (Q w) := hw.sub (contDiff_physicalLevelKernelTest hk hw hwc)
    have he := (hasDerivAt_physicalLevelTimeSlice hq a x).unique hd
    rw [← levelMidpointTimeDerivative_levelMidpointLowKernel hH hHp hg hc hell hlo hhi] at he
    change physicalLevelTimeDerivative (Q w) (a, x) - Q (physicalLevelTimeDerivative w) (a, x) = _
    rw [he]
    change _ - _ - _ = -physicalLevelKernelTest kt w (a, x)
    ring
  have hfm : Measurable f := hf ▸ ((contDiff_physicalLevelKernelTest
    (contDiff_levelMidpointTimeDerivative hk) hw hwc).continuous.neg.measurable)
  let u := fun z : ST ↦ (w z : ℂ)
  have hum : Continuous u := Complex.continuous_ofReal.comp hw.continuous
  have hu : MemLp u 2 (τ.prod volume) := hum.memLp_of_hasCompactSupport (show HasCompactSupport (Complex.ofReal ∘ w) from hwc.comp_left rfl)
  apply cutVelocity_prod_le (zero_le_one.trans hC) hum.measurable hu hfm
  filter_upwards [(memLp_slice_two_and_lpNorm_eq_of_prod hum.measurable hu).1, hdata] with a ha hda
  obtain ⟨_, _, hm, hn⟩ := hs r H g hH hHp hg hell a hda.1 hda.2.1 hda.2.2
    (hum.measurable.comp measurable_prodMk_left) ha
  have he : levelMidpointHighCutoffTimeSlice r H g lo hi a (u ∘ Prod.mk a) =
      fun x ↦ (f (a, x) : ℂ) := by
    funext x
    rw [hf]
    simp only [u, kt, k, levelMidpointHighCutoffTimeSlice, physicalLevelKernelTest, Pi.neg_apply,
      Function.comp_apply, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_neg]
  rw [he] at hm hn
  obtain ⟨hreal, he'⟩ := cutVelocity_ofReal_slice (hfm.comp measurable_prodMk_left) hm
  exact ⟨hreal, he' ▸ hn⟩

/-- Compare (8.16): the time derivative of the cut test is controlled by its saturated input
velocity and its displacement, including the time dependence of the physical midpoint kernel. -/
theorem exists_physicalLevelTimeDerivative_cut_le
    {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {K C r lo hi c D B : ℝ} (hK : 0 < K) (hC : 1 ≤ C) (hgap : 1 ≤ K / (2 * C))
    (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ M ≥ (0 : ℝ), ∀ {τ : Measure ℝ} [IsFiniteMeasureOnCompacts τ]
      {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {w : ST → ℝ},
      ContDiff ℝ ∞ H → (∀ a, 0 < H a) → (∀ i j, ContDiff ℝ ∞ (g i j)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
      (∀ᵐ a ∂τ, H a ≤ 1 ∧ |deriv H a / H a| ≤ D ∧
        (∀ i j x, |g i j (a, x)| ≤ D) ∧
        (∀ i j x, |deriv (fun t ↦ g i j (t, x)) a| ≤ D) ∧
        ∃ ext, LevelRampLowInputSymbolData S Sξ (H a) K C B a 1 9
          (physicalLevelMetricComplement H g lo hi) ext) →
      ContDiff ℝ ∞ w → HasCompactSupport w →
      let u := fun z : ST ↦ carrierR (H z.1) z.2 •
        weightedLevelTestFourier (physicalLevelTimeDerivative w) z
      let v := physicalLevelTimeDerivative (levelMidpointHighCutoff r H g lo hi w)
      MemLp u 2 (τ.prod volume) →
      MemLp v 2 (τ.prod volume) ∧ lpNorm v 2 (τ.prod volume) ≤ M *
        (lpNorm u 2 (τ.prod volume) + lpNorm (fun z ↦ (w z : ℂ)) 2 (τ.prod volume)) := by
  obtain ⟨M, hM, hvel⟩ := exists_levelMidpoint_cut_time_velocity_le hS hSξ hK hC hgap
    hr hlo hhi hc hD hB
  obtain ⟨J, hJ, hcomm⟩ := exists_levelMidpoint_time_commutator_le hlo hhi hc hD
  refine ⟨M + J, add_nonneg hM hJ, ?_⟩
  intro τ _ H g w hH hHp hg hell hdata hw hwc u v hu
  obtain ⟨hm, hn, _⟩ := hvel hH hHp hg hell hdata hw hwc hu
  obtain ⟨hm', hn'⟩ := hcomm (r := r) hH hHp hg hell
    (hdata.mono fun _ ha ↦ ⟨ha.2.1, ha.2.2.1, ha.2.2.2.1⟩) hw hwc
  let q := levelMidpointHighCutoff r H g lo hi (physicalLevelTimeDerivative w)
  change MemLp (v - q) 2 (τ.prod volume) at hm'
  have he : (v - q) + q = v := sub_add_cancel v q
  refine ⟨he ▸ hm'.add hm, ?_⟩
  rw [← he]
  refine (lpNorm_add_le hm' (by norm_num)).trans ((add_le_add hn' hn).trans ?_)
  rw [add_comm, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hJ) lpNorm_nonneg)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) lpNorm_nonneg)

/-- In a pairing as in (8.21), with the ramp of the formal proof: the separated basic ramp errors
vanish using the saturated velocity of the original tests. -/
theorem tendsto_graph_basic_ramp_error_pairing_of_saturated_velocity
    {τ : Measure ℝ} [IsFiniteMeasureOnCompacts τ]
    {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {K C J : ℝ} (hK : 0 < K) (hC : 1 ≤ C) (hgap : 1 ≤ K / (2 * C)) (hJ : 0 ≤ J)
    {lo hi κ D L r radius : ℝ} (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hκ : 0 < κ) (hD : 0 ≤ D) (hL : 0 ≤ L)
    {h N A R : ℕ → ℝ} {T : ℕ → Set ℝ} {x₀ : Space} {H : ℕ → ℝ → ℝ}
    {g : ℕ → Fin 3 → Fin 3 → ST → ℝ} {w V : ℕ → ST → ℝ}
    (hh : ∀ n, 0 < h n) (hN : ∀ n, 0 < N n) (hNlim : Tendsto N atTop atTop)
    (hNlog : ∀ n, N n ≤ Real.log (1 / h n)) (hR : ∀ n, 0 < R n)
    (hNR : ∀ n, N n ≤ R n ^ 2) (hT : ∀ n, IsCompact (T n))
    (hsmall : ∀ n, ∀ᵐ a ∂τ, H n a ≤ h n)
    (hH : ∀ n, ContDiff ℝ ∞ (H n)) (hHp : ∀ n a, 0 < H n a)
    (hg : ∀ n i j, ContDiff ℝ ∞ (g n i j))
    (hell : ∀ n (z : ST) (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g n i j z * ξ i * ξ j)
    (hgb : ∀ n, ∀ᵐ a ∂τ, ∀ i j x, |g n i j (a, x)| ≤ D)
    (hjets : ∀ᶠ n in atTop, ∀ᵐ a ∂τ, |deriv (H n) a / H n a| ≤ D ∧
      (∀ i j x, |deriv (fun t ↦ g n i j (t, x)) a| ≤ D) ∧
      ∃ ext, LevelRampLowInputSymbolData S Sξ (H n a) K C J a 1 9
        (physicalLevelMetricComplement (H n) (g n) lo hi) ext)
    (hLip : ∀ n, ∀ᵐ a ∂τ, ∀ x y : Space,
      |V n (a, x) - V n (a, y)| ≤ L * ‖x - y‖)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hV : ∀ n, ContDiff ℝ ∞ (V n))
    (hws : ∀ n, tsupport (w n) ⊆ T n ×ˢ Metric.closedBall x₀ radius) :
    let μ := τ.prod (volume : Measure Space)
    let Q n := levelMidpointHighCutoff r (H n) (g n) lo hi
    let v n := Q n (physicalLevelTimeDerivative (w n))
    let U n (z : ST) := carrierR (H n z.1) z.2 • weightedLevelTestFourier (physicalLevelTimeDerivative (w n)) z
    let W n (z : ST) : ℂ := w n z
    let θ n := levelRamp (A n) (R n)
    let f n (z : ST) : ℂ := (((2 * deriv (θ n) z.1) * v n z -
      θ n z.1 * (Q n (V n * w n) z - V n z * Q n (w n) z) : ℝ) : ℂ)
    (∃ B, ∀ᶠ n in atTop, MemLp (U n) 2 μ ∧ lpNorm (U n) 2 μ ^ 2 + lpNorm (W n) 2 μ ^ 2 ≤ B) →
    Tendsto (fun n ↦ ∫ z, f n z * W n z ∂μ) atTop (𝓝 0) := by
  intro μ Q v U W θ f hB
  obtain ⟨B, hB⟩ := hB
  obtain ⟨M, hM, hvel⟩ := exists_levelMidpoint_cut_time_velocity_le hS hSξ hK hC hgap
    hr hlo hhi hκ hD hJ
  apply tendsto_graph_basic_ramp_error_pairing (A := A) hr hlo hhi hκ hD hL hh hN hNlim
    hNlog hR hNR hT hsmall hH hHp hg hell hgb hLip hw hwc hV hws
  refine ⟨(M ^ 2 + 1) * B, ?_⟩
  filter_upwards [hB, hjets] with n hn hj
  have h₁ : h n ≤ 1 := by
    have hlog : 0 < Real.log (1 / h n) := (hN n).trans_le (hNlog n)
    have h' := (Real.log_pos_iff (div_nonneg zero_le_one (hh n).le)).mp hlog
    exact le_of_lt (by rwa [lt_div_iff₀ (hh n), one_mul] at h')
  have hdata : ∀ᵐ a ∂τ, H n a ≤ 1 ∧ |deriv (H n) a / H n a| ≤ D ∧
      (∀ i j x, |g n i j (a, x)| ≤ D) ∧
      (∀ i j x, |deriv (fun t ↦ g n i j (t, x)) a| ≤ D) ∧
      ∃ ext, LevelRampLowInputSymbolData S Sξ (H n a) K C J a 1 9
        (physicalLevelMetricComplement (H n) (g n) lo hi) ext := by
    filter_upwards [hsmall n, hgb n, hj] with a ha hb hc
    exact ⟨ha.trans h₁, hc.1, hb, hc.2⟩
  have hv := (hvel (hH n) (hHp n) (hg n) (hell n) hdata (hw n) (hwc n) hn.1).2.1
  change lpNorm (v n) 2 μ ≤ M * lpNorm (U n) 2 μ at hv
  change lpNorm (v n) 2 μ ^ 2 + lpNorm (W n) 2 μ ^ 2 ≤ _
  calc
    _ ≤ M ^ 2 * lpNorm (U n) 2 μ ^ 2 + lpNorm (W n) 2 μ ^ 2 := by
      rw [← mul_pow]
      exact add_le_add (pow_le_pow_left₀ lpNorm_nonneg hv 2) le_rfl
    _ ≤ (M ^ 2 + 1) * (lpNorm (U n) 2 μ ^ 2 + lpNorm (W n) 2 μ ^ 2) := by
      rw [add_mul, mul_add, one_mul]
      linarith only [mul_nonneg (sq_nonneg M) (sq_nonneg (lpNorm (W n) 2 μ)),
        sq_nonneg (lpNorm (U n) 2 μ)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hn.2 (by positivity)

local notation "μ₀" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- Lemma 8.2: the angular saturated transport has precisely the budget of the Fourier profile of
`q₀ h D w` in (8.5), used by the residual estimate. -/
theorem graph_join_saturated_angular_transport_norm (H : ℝ → ℝ) (v : ScalarCoordinates 3 → ℂ) :
    let Y := fun z : ST ↦ carrierR (H z.1) z.2 • physicalCarrierAngularProfile v z
    let Z := fun z : ST ↦ carrierQ (H z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H x.1 • v x) z
    (MemLp Y 2 μ₀ ↔ MemLp Z 2 volume) ∧ lpNorm Y 2 μ₀ = lpNorm Z 2 volume := by
  intro Y Z
  have he : Z = fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2) • scalarSpatialFourier v z := by
    funext z
    simp only [Z, scalarSpatialFourier_time_smul, smul_smul, carrierR, mul_comm]
  rw [he, ← Measure.volume_eq_prod]
  exact physicalCarrierAngularProfile_weight v (fun a ξ ↦ carrierR (H a) ξ)

/-- Section 8.8, with (8.5): only the high radial projection of the transport enters the signed
carrier. Its mass is bounded by the saturated transport and the displacement bracket, without a
uniform estimate on the unprojected transport. -/
theorem exists_graph_join_signed_mass_le_saturated_transport {A : ℝ} (hA : 0 ≤ A) :
    ∃ C ≥ (0 : ℝ), ∀ (b : Fin 3 → Fin 3 → ST → ℝ) (B : ST → Space)
      (w : ScalarCoordinates 3 → ℂ) {h δ : ℝ}, 0 < h →
      (∀ i j, Measurable (b i j)) → ContDiff ℝ ∞ B →
      (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false z ξ‖ ≤
        A * japaneseBracket ξ) → ContDiff ℝ ∞ w → HasCompactSupport w →
      let v := scalarTransport (fun i p ↦ B (levelPhysicalCoordinates p) i) w
      let F := fun z : ST ↦ carrierR (carrierScale h δ z.1) z.2 • physicalCarrierAngularProfile v z
      MemLp F 2 μ₀ → ∀ plus,
      let u := graphJoinPhysicalMixedMode b B w h δ plus
      Measurable u ∧ MemLp u 2 μ₀ ∧
        lpNorm u 2 μ₀ ^ 2 ≤ C * (adjointBracketNorm w ^ 2 + lpNorm F 2 μ₀ ^ 2) := by
  obtain ⟨E, hE, hdisp⟩ := exists_graph_join_logBand_displacement_bound hA
  refine ⟨E ^ 2 + 2, by positivity, ?_⟩
  intro b B w h δ hh hb hB hbA hw hwc v F hF plus u
  let H := carrierScale h δ
  let χ := fun t ↦ Real.smoothTransition (t - 1)
  let Y := fun z : ST ↦ carrierP χ (H z.1) z.2 • physicalCarrierAngularProfile v z
  let X := graphJoinPhysicalMixedMode b B w h δ true + graphJoinPhysicalMixedMode b B w h δ false
  obtain ⟨hXm, hX₂, hXn⟩ := hdisp b B w h δ hb hbA hw hwc
  have hv : IsTest v := isTest_transport (fun i ↦
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp (hB.comp levelPhysicalCoordinates.contDiff)) ⟨hw, hwc⟩
  have hHm : Measurable H := ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hχm : Measurable (fun z : ST ↦ carrierP χ (H z.1) z.2) :=
    Real.smoothTransition.continuous.measurable.comp (((hHm.comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)).sub_const _)
  have hYm : Measurable Y := hχm.smul
    (((measurable_scalarSpatialFourier hv.1.continuous).comp adjointAngularCoordinates.symm.measurable).const_smul _)
  have hHp (t : ℝ) : 0 ≤ H t := mul_nonneg hh.le (Real.exp_pos _).le
  obtain ⟨hY, hYn⟩ := memLp_and_lpNorm_le_of_bound (C := Real.sqrt 2) hYm.aestronglyMeasurable hF
    (Real.sqrt_nonneg _) (fun z ↦ by
      have hb := abs_high_carrierP_le_carrierR (χ := χ) (hHp z.1) (a := 1) zero_lt_one
        (fun t ↦ by
          dsimp [χ]
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _) (fun t ht ↦ Real.smoothTransition.zero_of_nonpos
          (sub_nonpos.mpr ht)) z.2
      have hR : 0 ≤ carrierR (H z.1) z.2 := mul_nonneg (hHp _) (carrierQ_pos_le_bracket _ _).1.le
      simp only [Y, F, H, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa only [min_self, div_one] using hb) (norm_nonneg _))
  let ε : ℂ := if plus then -Complex.I else Complex.I
  have hε : ‖ε‖ = 1 := by cases plus <;> simp [ε]
  have he : u = (1 / 2 : ℂ) • (X + ε • Y) := by
    funext z
    cases plus <;> simp only [u, X, Y, ε, v, H, χ, graphJoinPhysicalMixedMode, ite_true,
      ite_false, Bool.false_eq_true, highSignPlus, highSignMinus, positiveFrequencyState,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring
  have hu : MemLp u 2 μ₀ := he ▸ (hX₂.add (hY.const_smul ε)).const_smul (1 / 2 : ℂ)
  have hn : lpNorm u 2 μ₀ ≤ (1 / 2) * (E * adjointBracketNorm w + Real.sqrt 2 * lpNorm F 2 μ₀) := by
    rw [he, lpNorm_const_smul, coe_nnNorm, norm_div, norm_one,
      show ‖(2 : ℂ)‖ = 2 by exact Complex.norm_ofNat 2]
    apply mul_le_mul_of_nonneg_left ((lpNorm_add_le hX₂ (by norm_num)).trans ?_) (by norm_num)
    rw [lpNorm_const_smul, coe_nnNorm, hε, one_mul]
    exact add_le_add hXn hYn
  refine ⟨he ▸ (hXm.add (hYm.const_smul ε)).const_smul (1 / 2 : ℂ), hu, ?_⟩
  calc
    _ ≤ _ := pow_le_pow_left₀ lpNorm_nonneg hn 2
    _ ≤ (E * adjointBracketNorm w) ^ 2 + (Real.sqrt 2 * lpNorm F 2 μ₀) ^ 2 := by
      nlinarith only [sq_nonneg (E * adjointBracketNorm w - Real.sqrt 2 * lpNorm F 2 μ₀),
        sq_nonneg (E * adjointBracketNorm w), sq_nonneg (Real.sqrt 2 * lpNorm F 2 μ₀)]
    _ ≤ _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg E)) (sq_nonneg _))

/-- For (8.30), with (8.5): the discarded divided drift on the actual signed carrier has
inverse-length cost in the saturated transport budget. -/
theorem exists_graph_join_signed_divided_drift_tail_le_of_saturated_transport
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A M : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ (b : Fin 3 → Fin 3 → ST → ℝ) (B : ST → Space)
      (w : ScalarCoordinates 3 → ℂ) {h δ : ℝ} (plus : Bool), 0 < h →
      (∀ i j, Measurable (b i j)) → ContDiff ℝ ∞ B →
      (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) false z ξ‖ ≤
        M * japaneseBracket ξ) → ContDiff ℝ ∞ w → HasCompactSupport w →
      ∀ {s : Set ℝ} {N : ℝ}, 0 < N →
      ∀ {U : ℝ → Set Space} {q d : ℝ → Space → Space → ℂ} {χ : ℝ → Space → ℝ},
      Measurable (fun z : ST ↦ χ z.1 z.2) →
      Measurable (fun z : ℝ × Space × Space ↦ q z.1 z.2.1 z.2.2) →
      Measurable (fun z : ℝ × Space × Space ↦ d z.1 z.2.1 z.2.2) →
      let τ := (volume : Measure ℝ).restrict s
      let H := carrierScale h δ
      (∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ 1 ∧ N ≤ Real.log (1 / H t) ∧
        (∀ z, χ t z ∈ Icc (0 : ℝ) 1) ∧
        (∀ l x, ‖q t l x‖ ≤ Q * H t ^ (-(1 / 100 : ℝ))) ∧
        (∀ l x, ‖d t l x‖ ≤ A * (1 + ‖H t • x‖)) ∧
        (∀ l x, q t l x ≠ 0 → H t • x ∈ U t) ∧
        (∀ z ∈ U t, ‖z‖ ≤ R * (1 + Real.log (1 / H t) / a)) ∧
        (∀ z ∈ U t, ∀ v, χ t v ≠ 1 → c ≤ ‖z - v‖)) →
      let u := graphJoinPhysicalMixedMode b B w h δ plus
      let e (t : ℝ) := weylPairIntegral μ ν
        (fun p y ↦ weylComposeAmplitude (q t)
          (fun l x ↦ ((1 - χ t (H t • x) : ℝ) : ℂ) * d t l x) p.1 p.2 y) (fun x ↦ u (t, x))
      let f (t : ℝ) := (2 * (H t)⁻¹) * (∫ x, ⟪u (t, x), e t x⟫_ℂ).re
      let v := scalarTransport (fun i p ↦ B (levelPhysicalCoordinates p) i) w
      let F := fun z : ST ↦ carrierR (H z.1) z.2 • physicalCarrierAngularProfile v z
      MemLp F 2 μ₀ → Measurable f ∧ Integrable f τ ∧
        ‖∫ t, f t ∂τ‖ ≤ C / N * (adjointBracketNorm w ^ 2 + lpNorm F 2 μ₀ ^ 2) := by
  obtain ⟨C, hC, htail⟩ := exists_logBand_integrated_divided_drift_tail_le ha hc hR hQ hA hμ hν
  obtain ⟨D, hD, hmass⟩ := exists_graph_join_signed_mass_le_saturated_transport hM
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro b B w h δ plus hh hb hB hbA hw hwc s N hN U q d χ hχ hq hd τ H hdata u e f v F hF
  obtain ⟨hum, hu, huB⟩ := hmass b B w hh hb hB hbA hw hwc hF plus
  have hHm : Measurable H := ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
  have hmeasure : τ.prod (volume : Measure Space) ≤ μ₀ := Measure.prod_mono Measure.restrict_le_self le_rfl
  obtain ⟨hfm, hfi, hfn⟩ := htail hN hHm hχ hq hd hum (hu.mono_measure hmeasure) hdata
  have hlp : lpNorm u 2 (τ.prod volume) ≤ lpNorm u 2 μ₀ :=
    ENNReal.toNNReal_mono hu.eLpNorm_ne_top (eLpNorm_mono_measure u hmeasure)
  refine ⟨hfm, hfi, hfn.trans ?_⟩
  calc
    _ ≤ C / N * lpNorm u 2 μ₀ ^ 2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ lpNorm_nonneg hlp 2) (div_nonneg hC hN.le)
    _ ≤ C / N * (D * (adjointBracketNorm w ^ 2 + lpNorm F 2 μ₀ ^ 2)) :=
      mul_le_mul_of_nonneg_left huB (div_nonneg hC hN.le)
    _ = _ := by ring

/-- For the proof of (8.14), with (8.5): the rapid reciprocal contribution and the divided drift are
jointly controlled on the signed carrier with no uncut velocity budget. -/
theorem exists_graph_join_logBand_rapid_add_divided_drift_tail_le_of_saturated_transport
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a c R Q A M K S : ℝ} (ha : 0 < a) (hc : 0 < c) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    ∃ C ≥ (0 : ℝ), ∀ (b : Fin 3 → Fin 3 → ST → ℝ) (B : ST → Space)
      (w : ScalarCoordinates 3 → ℂ) {h : ℝ}, 0 < h → ∀ (δ : ℝ) (V : ℝ → ℝ) (plus : Bool),
      ContDiff ℝ ∞ w → HasCompactSupport w → Measurable V → ContDiff ℝ ∞ B →
      (∀ i j, Measurable (b i j)) →
      (∀ t z ξ, ‖graphJoinMetricSignedAmplitude (fun i j y ↦ b i j (t, y)) false z ξ‖ ≤
        M * japaneseBracket ξ) →
      ∀ {s : Set ℝ} {N D : ℝ}, MeasurableSet s → 1 ≤ N → 0 ≤ D →
      let H := carrierScale h δ
      (∀ t ∈ s, (H t ^ 2)⁻¹ ≤ D) →
      ∀ {q qd d : ℝ → Space → Space → ℂ} {χ : ℝ → Space → ℝ} {U : ℝ → Set Space},
      (∀ t ∉ s, q t = 0) → (∀ t z ξ, H t * japaneseBracket ξ < N → q t z ξ = 0) →
      (∀ t z ξ, star (q t (-z) ξ) = q t z ξ) →
      (∀ (f : ℝ → Space → Space → ℂ), f ∈ ({q, qd, d} : Set _) →
        Measurable (fun p : ℝ × Space × Space ↦ f p.1 p.2.1 p.2.2)) →
      Measurable (fun z : ST ↦ χ z.1 z.2) →
      ∀ (hq : ∀ t, WeylAmplitudeBounds (q t) 0),
      (∀ t, (hq t).C₀ ≤ K ∧ (hq t).C₁ ≤ K) →
      let p (t : ℝ) (z ξ : Space) := ((V t / 2 : ℝ) : ℂ) *
        graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (t, x)) true z ξ
      ∀ (hp : ∀ t, WeylAmplitudeBounds (p t) (-1)),
      (∀ t, (hp t).C₀ ≤ S ∧ (hp t).C₁ ≤ S) →
      let τ := (volume : Measure ℝ).restrict s
      (∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ 1 ∧ N ≤ Real.log (1 / H t) ∧
        (∀ z, χ t z ∈ Icc (0 : ℝ) 1) ∧
        (∀ l x, ‖qd t l x‖ ≤ Q * H t ^ (-(1 / 100 : ℝ))) ∧
        (∀ l x, ‖d t l x‖ ≤ A * (1 + ‖H t • x‖)) ∧
        (∀ l x, qd t l x ≠ 0 → H t • x ∈ U t) ∧
        (∀ z ∈ U t, ‖z‖ ≤ R * (1 + Real.log (1 / H t) / a)) ∧
        (∀ z ∈ U t, ∀ v, χ t v ≠ 1 → c ≤ ‖z - v‖)) →
      let u := graphJoinPhysicalMixedMode b B w h δ plus
      let Z := graphJoinPhysicalMixedMode b B w h δ true + graphJoinPhysicalMixedMode b B w h δ false
      let F (x : ST) := weylFourierOp highSignedShiftMeasure
        (graphJoinRapidReciprocalAmplitude (fun i j y ↦ b i j (x.1, y)) (H x.1) (V x.1))
        (fun ξ ↦ Z (x.1, ξ)) x.2
      let e (t : ℝ) := weylPairIntegral μ ν
        (fun p y ↦ weylComposeAmplitude (qd t)
          (fun l x ↦ ((1 - χ t (H t • x) : ℝ) : ℂ) * d t l x) p.1 p.2 y) (fun x ↦ u (t, x))
      let f (t : ℝ) := (2 * (H t)⁻¹) * (∫ x, ⟪u (t, x), e t x⟫_ℂ).re
      let v := scalarTransport (fun i p ↦ B (levelPhysicalCoordinates p) i) w
      let Y := fun z : ST ↦ carrierR (H z.1) z.2 • physicalCarrierAngularProfile v z
      MemLp Y 2 μ₀ →
      |2 * (graphJoinMidpointPairing highSignedShiftMeasure q F Z).im + ∫ t, f t ∂τ| ≤
        C / N * (adjointBracketNorm w ^ 2 + lpNorm Y 2 μ₀ ^ 2) := by
  obtain ⟨C₁, hC₁, hrapid⟩ := exists_abs_graph_join_physical_logBand_rapid_le hM hK hS
  obtain ⟨C₂, hC₂, htail⟩ := exists_graph_join_signed_divided_drift_tail_le_of_saturated_transport
    ha hc hR hQ hA hM hμ hν
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro b B w h hh δ V plus hw hwc hVm hB hb hbM s N D hs hN hD H hHD
    q qd d χ U hqs hband hqr hm hχ hq hqK p hp hpS τ hdata u Z F e f v Y hY
  have h₁ := hrapid b B w hh δ V hw hwc hVm hb hbM hs hN hD hHD hqs hband
    (hm q (by simp)) hqr hq hqK hp hpS
  have h₂ := htail b B w plus hh hb hB hbM hw hwc
    (zero_lt_one.trans_le hN) hχ (hm qd (by simp)) (hm d (by simp)) hdata hY
  change |2 * (graphJoinMidpointPairing highSignedShiftMeasure q F Z).im| ≤ C₁ / N * adjointBracketNorm w ^ 2 at h₁
  have h₂' : |∫ t, f t ∂τ| ≤ C₂ / N * (adjointBracketNorm w ^ 2 + lpNorm Y 2 μ₀ ^ 2) := h₂.2.2
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂').trans ?_)
  calc
    _ ≤ C₁ / N * (adjointBracketNorm w ^ 2 + lpNorm Y 2 μ₀ ^ 2) +
        C₂ / N * (adjointBracketNorm w ^ 2 + lpNorm Y 2 μ₀ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
        (div_nonneg hC₁ (zero_le_one.trans hN))) le_rfl
    _ = _ := by ring

end NLW
