module

public import NLW.Scalar.LevelCommonRadiusRamp
public import NLW.Scalar.LevelGapCommutator
public import NLW.Scalar.LevelGapPhysicalFactors
public import NLW.Scalar.LevelGapPhysicalEnergyAssembly

import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.WeightedFourierPhysical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Spacetime norms for the neighboring physical gap commutators -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "norm₂" f:arg => lpNorm f 2 (volume : Measure Space)

private theorem memLp_gap_compact_fourier {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (a : ℝ) :
    MemLp (weightedLevelTestFourier f) 2 (sourceTailMeasure a) := by
  have hm := memLp_weighted_spatial_fourier_wave
    (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero)
    a (w := fun _ ↦ 1) measurable_const continuousOn_const (j := 0) (by norm_num)
  have heq : backwardSourceMeasure a = sourceTailMeasure a := by
    rw [backwardSourceMeasure, sourceTailMeasure, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ]
  change MemLp (fun z : ST ↦ 𝓕 (fun x : Space ↦ (f (z.1, x) : ℂ)) z.2)
    2 (sourceTailMeasure a)
  simpa only [heq, zpow_zero, mul_one, one_smul, Function.comp_apply, Complex.ofRealCLM_apply] using hm

private theorem fourier_gap_weighted_slice (F : ℝ → ℝ) (f : ST → ℝ) (a : ℝ) :
    (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F f) (a, ξ)) =
      Real.exp (-F a) • 𝓕 (fun x : Space ↦ (f (a, x) : ℂ)) := by
  funext ξ
  simp only [weightedLevelTestFourier, physicalLevelWeightedTest, Real.fourier_eq,
    Complex.ofReal_mul, ← Complex.real_smul, smul_comm _ (Real.exp (-F a)),
    integral_smul, Pi.smul_apply]

/-- Plancherel on each spatial slice and Fubini identify the exact Fourier
tail norm with the integral of the squared physical slice norms. -/
theorem compact_gap_fourier_sq_eq_interval
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {a b : ℝ} (hab : a ≤ b) (hend : ∀ t > b, ∀ x : Space, f (t, x) = 0) :
    let s (t : ℝ) := norm₂ (fun x : Space ↦ (f (t, x) : ℂ)) ^ 2
    IntervalIntegrable s volume a b ∧
      lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a) ^ 2 =
        ∫ t in a..b, s t := by
  intro s
  have hm := memLp_gap_compact_fourier hf hfc a
  obtain ⟨hi, heq⟩ := integrable_lpNorm_two_sq_and_integral_eq hm
  have hs (t : ℝ) :
      lpNorm (fun ξ ↦ weightedLevelTestFourier f (t, ξ)) 2 volume ^ 2 = s t := by
    let p := weightedPhysicalTestSlice (fun z : ST ↦ (f z : ℂ))
      (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero) t
    have hp : (p : Space → ℂ) = fun x ↦ (f (t, x) : ℂ) :=
      funext (weightedPhysicalTestSlice_apply _ _ t)
    change norm₂ (𝓕 (fun x : Space ↦ (f (t, x) : ℂ))) ^ 2 = _
    simpa only [hp, s] using congrArg (fun n : ℝ ↦ n ^ 2)
      (memLp_fourier_and_lpNorm_eq p.integrable (p.memLp 2 (by norm_num) volume)).2
  have hsi : Integrable s (volume.restrict (Ioi a)) :=
    hi.congr (.of_forall hs)
  refine ⟨intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.2
    (hsi.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)), ?_⟩
  have hn : ‖hm.toLp (weightedLevelTestFourier f)‖ =
      lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a) := by
    rw [Lp.norm_toLp, toReal_eLpNorm]
  rw [intervalIntegral.integral_of_le hab, ← hn]
  refine heq.symm.trans ?_
  calc
    _ = ∫ t in Ioi a, s t := integral_congr_ae (.of_forall hs)
    _ = ∫ t in Ioi a, (Ioc a b).indicator s t := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      by_cases htb : t ≤ b
      · rw [indicator_of_mem (show t ∈ Ioc a b from ⟨ht, htb⟩)]
      · rw [indicator_of_notMem (show t ∉ Ioc a b from fun h ↦ htb h.2)]
        have hz : (fun x : Space ↦ (f (t, x) : ℂ)) = 0 :=
          funext fun x ↦ by rw [hend t (lt_of_not_ge htb) x, Complex.ofReal_zero, Pi.zero_apply]
        simp only [s, hz, lpNorm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = ∫ t in Ioc a b, s t := by
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- A proper spatial kernel preserves a closed compact time window for the
physical gap commutator, including the two applications of the differential operator. -/
theorem physical_level_gap_commutator_test
    {k : ST × Space → ℝ} {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {V w : ST → ℝ} {b r R : ℝ} {x₀ : Space} {T : Set ℝ}
    (hr : 0 ≤ r) (hT : IsCompact T) (hk : ContDiff ℝ ∞ k)
    (hkr : ∀ z x, r < dist z.2 x → k (z, x) = 0)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ ∞ θ) :
    let P := physicalLevelOperator B g V b
    let Q := fun u ↦ u - physicalLevelKernelTest k u
    let f := fun z : ST ↦ θ z.1 * (P (Q w) z - Q (P w) z)
    ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ T ×ˢ Metric.closedBall x₀ (R + r) := by
  intro P Q f
  let S := T ×ˢ Metric.closedBall x₀ (R + r)
  have hSc : IsCompact S := hT.prod (isCompact_closedBall _ _)
  have hQ {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
      (hus : tsupport u ⊆ T ×ˢ Metric.closedBall x₀ R) :
      ContDiff ℝ ∞ (Q u) ∧ tsupport (Q u) ⊆ S := by
    refine ⟨hu.sub (contDiff_physicalLevelKernelTest hk hu huc), ?_⟩
    apply (tsupport_sub _ _).trans
    apply union_subset
    · exact hus.trans (prod_mono_right (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hr)))
    · exact tsupport_physicalLevelKernelTest_subset hT.isClosed hkr hus
  obtain ⟨hPw, hPws⟩ := physicalLevelOperator_test hB hg hV b hw
  obtain ⟨hQw, hQws⟩ := hQ hw hwc hws
  obtain ⟨hQPw, hQPws⟩ := hQ hPw
    (hwc.of_isClosed_subset (isClosed_tsupport _) hPws) (hPws.trans hws)
  obtain ⟨hPQw, hPQws⟩ := physicalLevelOperator_test hB hg hV b hQw
  have hsub : tsupport (P (Q w) - Q (P w)) ⊆ S :=
    (tsupport_sub _ _).trans (union_subset (hPQws.trans hQws) hQPws)
  have hfs : tsupport f ⊆ S := Subset.trans tsupport_mul_subset_right hsub
  exact ⟨(hθ.comp contDiff_fst).mul (hPQw.sub hQPw),
    hSc.of_isClosed_subset (isClosed_tsupport _) hfs, hfs⟩

private theorem memLp_gap_compact_slice {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (t : ℝ) :
    MemLp (fun x : Space ↦ (f (t, x) : ℂ)) 2 volume := by
  let p := weightedPhysicalTestSlice (fun z : ST ↦ (f z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero) t
  have hp : (p : Space → ℂ) = fun x ↦ (f (t, x) : ℂ) :=
    funext (weightedPhysicalTestSlice_apply _ _ t)
  rw [← hp]
  exact p.memLp 2 (by norm_num) volume

/-- The squared Fourier norm of a difference of compact tests is paid by
twice each of their squared spacetime norms. -/
theorem compact_gap_fourier_sub_sq_le
    {f g : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    {a b : ℝ} (hab : a ≤ b)
    (hfb : ∀ t > b, ∀ x : Space, f (t, x) = 0)
    (hgb : ∀ t > b, ∀ x : Space, g (t, x) = 0) :
    lpNorm (weightedLevelTestFourier (f - g)) 2 (sourceTailMeasure a) ^ 2 ≤
      2 * (lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a) ^ 2 +
        lpNorm (weightedLevelTestFourier g) 2 (sourceTailMeasure a) ^ 2) := by
  obtain ⟨hfi, hfe⟩ := compact_gap_fourier_sq_eq_interval hf hfc hab hfb
  obtain ⟨hgi, hge⟩ := compact_gap_fourier_sq_eq_interval hg hgc hab hgb
  obtain ⟨hsi, hse⟩ := compact_gap_fourier_sq_eq_interval (f := f - g) (hf.sub hg) (hfc.sub hgc) hab
    (fun t ht x ↦ by simp only [Pi.sub_apply, hfb t ht x, hgb t ht x, sub_self])
  dsimp only at hfi hfe hgi hge hsi hse
  rw [hse, hfe, hge, ← intervalIntegral.integral_add hfi hgi,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab hsi ((hfi.add hgi).const_mul 2)
  intro t _
  let u := fun x : Space ↦ (f (t, x) : ℂ)
  let v := fun x : Space ↦ (g (t, x) : ℂ)
  have hsub : (fun x : Space ↦ ((f - g) (t, x) : ℂ)) = u - v :=
    funext fun x ↦ Complex.ofReal_sub _ _
  rw [hsub]
  calc
    _ ≤ (norm₂ u + norm₂ v) ^ 2 := pow_le_pow_left₀ lpNorm_nonneg
      (lpNorm_sub_le (memLp_gap_compact_slice hf hfc t) (by norm_num)) _
    _ ≤ 2 * (norm₂ u ^ 2 + norm₂ v ^ 2) := by
      nlinarith only [sq_nonneg (norm₂ u - norm₂ v)]

/-- Compact time intervals see only the stages active at the upper endpoint. -/
theorem sourceActiveLevels_subset_of_time_le
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) {t b : ℝ} (ht : t ≤ b) :
    sourceActiveLevels B hB t ⊆ sourceActiveLevels B hB b := by
  intro i hi
  exact mem_sourceActiveLevels.mpr ((mem_sourceActiveLevels.mp hi).trans ht)

/-- The Fourier slice of a ramped transition commutator vanishes at an
inactive stage, independently of the values of its unactivated slice. -/
theorem physical_level_gap_fourier_eq_zero_of_inactive
    {A : ℕ → ℝ} (hstart : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {i : ℕ} (hA : 0 < A i) {a : ℝ}
    (hi : i ∉ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hstart a)
    (F : ℝ → ℝ) (f : ST → ℝ) :
    (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F
      (fun z ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 * f z)) (a, ξ)) = 0 := by
  have ha : a ≤ A i - Real.sqrt (A i) :=
    (lt_of_not_ge (fun h ↦ hi (mem_sourceActiveLevels.mpr h))).le
  have hr := levelRamp_eq_zero (Real.sqrt_pos.mpr hA) ha
  funext ξ
  simp only [weightedLevelTestFourier, physicalLevelWeightedTest, hr, zero_mul, mul_zero,
    Complex.ofReal_zero, Real.fourier_eq, smul_zero, integral_zero, Pi.zero_apply]

/-- Integrate a stage-dependent squared truncation bound over a compact
time interval. Finiteness of the active stage count gives integrability
while the bound retains the coefficient of each stage. -/
theorem integral_gap_truncation_sq_le_quarter_density
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) {D : ℕ → ℝ}
    {a b : ℝ} (hab : a ≤ b) {H X Y e : ℝ → ℝ}
    (hH : ∀ t ∈ Icc a b, 0 < H t ∧ H t ≤ 1)
    (he : IntervalIntegrable (fun t ↦ e t ^ 2) volume a b)
    (hd : IntervalIntegrable (fun t ↦ H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)) volume a b)
    (hbound : ∀ t ∈ Icc a b, |e t| ≤
      D (sourceActiveLevels B hB t).card * H t ^ 3 * (X t + Y t)) :
    let ρ := fun t ↦ (2 * D (sourceActiveLevels B hB t).card ^ 2) *
      (H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2))
    IntervalIntegrable ρ volume a b ∧ (∫ t in a..b, e t ^ 2) ≤ ∫ t in a..b, ρ t := by
  intro ρ
  let N := fun t ↦ (sourceActiveLevels B hB t).card
  let m := ∑ k ∈ Finset.range (N b + 1), D k ^ 2
  let q := fun t ↦ H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)
  have hn : Monotone N := fun _ _ h ↦ Finset.card_le_card (sourceActiveLevels_subset_of_time_le hB h)
  have hq (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ q t :=
    mul_nonneg (Real.rpow_nonneg (hH t ht).1.le _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hi : IntervalIntegrable ρ volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hd ⊢
    have hDm : Measurable (fun t ↦ 2 * D (N t) ^ 2) :=
      measurable_const.mul (((measurable_of_countable D).comp hn.measurable).pow_const 2)
    refine (hd.const_mul (2 * m)).mono_nonneg
      (hDm.aestronglyMeasurable.mul hd.aestronglyMeasurable) ?_ ?_
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hq t ht)
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
      have hmem : N t ∈ Finset.range (N b + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hn ht.2))
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun k ↦ D k ^ 2) (fun k _ ↦ sq_nonneg (D k)) hmem)
          (by norm_num)) (hq t ht)
  refine ⟨hi, intervalIntegral.integral_mono_on hab he hi ?_⟩
  intro t ht
  have hpow : H t ^ (6 : ℕ) ≤ H t ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (hH t ht).1 (hH t ht).2 (by norm_num)
  have hxy : (X t + Y t) ^ 2 ≤ 2 * (X t ^ 2 + Y t ^ 2) := by
    nlinarith only [sq_nonneg (X t - Y t)]
  calc
    e t ^ 2 = |e t| ^ 2 := (sq_abs _).symm
    _ ≤ (D (N t) * H t ^ 3 * (X t + Y t)) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hbound t ht) _
    _ = D (N t) ^ 2 * H t ^ (6 : ℕ) * (X t + Y t) ^ 2 := by ring
    _ ≤ D (N t) ^ 2 * H t ^ (1 / 4 : ℝ) * (2 * (X t ^ 2 + Y t ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) hxy (sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hH t ht).1.le _))
    _ = ρ t := by dsimp only [ρ, N]; ring

/-- Insert the two supported, weighted transition commutators into the
Fourier gap slot of the physical level estimate. At level zero the left
cutoff is the identity and has zero commutator. -/
theorem physical_level_gap_neighbor_fourier_sq_le
    {r R c b γ δ a₀ a₁ : ℝ} {x₀ : Space} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {K width A t : ℕ → ℝ}
    (hr : 0 < r) (ha : a₀ ≤ a₁) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hK : ∀ i, 0 < K i) (hwid : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ Icc a₀ a₁ ×ˢ Metric.closedBall x₀ R)
    {X Y : ℝ → ℝ} {C : ℕ → ℝ → ℝ} (j : ℕ) :
    let lo := levelTransitionLo K width
    let hi := levelTransitionHi K width
    let kernels := levelPhysicalCutoffKernels r H g lo hi
    let P := physicalLevelOperator B g V b
    let F := smoothLevel γ (δ / 32) A t j
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (P (Q i w) z - Q i (P w) z)
    let gapPart := (if j = 0 then 0 else gap (j - 1)) - gap j
    let ρ := fun a ↦ H a ^ (1 / 4 : ℝ) * (X a ^ 2 + Y a ^ 2)
    (∀ i, (j = i ∨ j = i + 1) →
      IntervalIntegrable (fun a ↦ C i a * ρ a) volume a₀ a₁ ∧
      lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F (gap i)))
        2 (sourceTailMeasure a₀) ^ 2 ≤ ∫ a in a₀..a₁, C i a * ρ a) →
    lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F gapPart))
      2 (sourceTailMeasure a₀) ^ 2 ≤
        ∫ a in a₀..a₁, (2 * ((if j = 0 then 0 else C (j - 1) a) + C j a)) * ρ a := by
  intro lo hi kernels P F Q gap gapPart ρ hcost
  let f := fun i ↦ physicalLevelWeightedTest F (gap i)
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hwid i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    let h := levelTransition_bounds (hK i) (hwid i)
    h.2.1.trans h.2.2.1
  have hF : ContDiff ℝ ∞ F := contDiff_smoothLevel γ (δ / 32) A t j
  have hf (i : ℕ) :
      ContDiff ℝ ∞ (f i) ∧ HasCompactSupport (f i) ∧
        (∀ a > a₁, ∀ x : Space, f i (a, x) = 0) := by
    have hk : ContDiff ℝ ∞ (kernels i) :=
      contDiff_levelMidpointLowKernel hH hHp hg hc hell (hlo i) (hhi i)
    have hkr : ∀ z x, r < dist z.2 x → kernels i (z, x) = 0 :=
      levelMidpointLowKernel_eq_zero_of_lt_dist hr H g (lo i) (hi i)
    have hθ : ContDiff ℝ ∞ (fun a ↦ Real.exp (-F a) *
        levelRamp (A i) (Real.sqrt (A i)) a) :=
      hF.neg.exp.mul (contDiff_levelRamp _ _)
    let v := fun z : ST ↦ (Real.exp (-F z.1) * levelRamp (A i) (Real.sqrt (A i)) z.1) *
      (P (Q i w) z - Q i (P w) z)
    have hv : f i = v := funext fun z ↦ (mul_assoc _ _ _).symm
    obtain ⟨hvs, hvc, hvt⟩ := physical_level_gap_commutator_test (b := b) hr.le
      isCompact_Icc hk hkr hB hg hV hw hwc hws _ hθ
    rw [hv]
    exact ⟨hvs, hvc, fun a hia x ↦ image_eq_zero_of_notMem_tsupport
      fun h ↦ (not_le_of_gt hia) (hvt h).1.2⟩
  let left := if j = 0 then (0 : ST → ℝ) else f (j - 1)
  have hleft : ContDiff ℝ ∞ left ∧ HasCompactSupport left ∧
      (∀ a > a₁, ∀ x : Space, left (a, x) = 0) := by
    by_cases hj : j = 0
    · simpa only [left, hj, ite_true] using
        (show ContDiff ℝ ∞ (0 : ST → ℝ) ∧ HasCompactSupport (0 : ST → ℝ) ∧
            (∀ a > a₁, ∀ x : Space, (0 : ST → ℝ) (a, x) = 0) from
          ⟨contDiff_const, HasCompactSupport.zero, fun _ _ _ ↦ rfl⟩)
    · simpa only [left, hj, ite_false] using hf (j - 1)
  have heq : physicalLevelWeightedTest F gapPart = left - f j := by
    funext z
    by_cases hj : j = 0
    · simp only [physicalLevelWeightedTest, gapPart, hj, ite_true, Pi.sub_apply, Pi.zero_apply,
        zero_sub, Pi.neg_apply, mul_neg, left, f]
    · simp only [physicalLevelWeightedTest, gapPart, hj, ite_false, Pi.sub_apply, mul_sub, left, f]
  have hleftCost : lpNorm (weightedLevelTestFourier left) 2 (sourceTailMeasure a₀) ^ 2 ≤
      ∫ a in a₀..a₁, (if j = 0 then 0 else C (j - 1) a) * ρ a := by
    by_cases hj : j = 0
    · have hzero : weightedLevelTestFourier (0 : ST → ℝ) = 0 := by
        funext z
        simp only [weightedLevelTestFourier, Pi.zero_apply, Complex.ofReal_zero, Real.fourier_eq,
          smul_zero, integral_zero]
      simp only [left, hj, ite_true, hzero, lpNorm_zero, zero_pow (by decide : 2 ≠ 0),
        zero_mul, intervalIntegral.integral_zero, le_refl]
    · simpa only [left, hj, ite_false] using
        (hcost (j - 1) (Or.inr (by omega : j = j - 1 + 1))).2
  have hleftI : IntervalIntegrable
      (fun a ↦ (if j = 0 then 0 else C (j - 1) a) * ρ a) volume a₀ a₁ := by
    by_cases hj : j = 0
    · simpa only [hj, ite_true, zero_mul] using (intervalIntegrable_const
        (μ := (volume : Measure ℝ)) (a := a₀) (b := a₁) (c := (0 : ℝ)))
    · simpa only [hj, ite_false] using
        (hcost (j - 1) (Or.inr (by omega : j = j - 1 + 1))).1
  rw [heq]
  refine (compact_gap_fourier_sub_sq_le hleft.1 hleft.2.1 (hf j).1 (hf j).2.1
    ha hleft.2.2 (hf j).2.2).trans ?_
  calc
    _ ≤ 2 * ((∫ a in a₀..a₁, (if j = 0 then 0 else C (j - 1) a) * ρ a) +
        (∫ a in a₀..a₁, C j a * ρ a)) :=
      mul_le_mul_of_nonneg_left (add_le_add hleftCost (hcost j (Or.inl rfl)).2) (by norm_num)
    _ = _ := by
      rw [← intervalIntegral.integral_add hleftI (hcost j (Or.inl rfl)).1,
        ← intervalIntegral.integral_const_mul]
      apply congrArg (fun f : ℝ → ℝ ↦ ∫ a in a₀..a₁, f a)
      funext a
      ring

/-- Use the same integrated Hill square in the cutoff-operator bound for
each neighboring weight. The smaller exponential for the later level
also preserves the local mass and separated-error bounds. -/
theorem weighted_level_gap_cutoff_operators_neighboring
    {a b C M : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    {H F G θ X Y T₁ T₂ : ℝ → ℝ} {u z g : ℝ → L²}
    {A R E : ℝ → L² →L[ℂ] L²}
    (hF : Continuous F) (hG : Continuous G) (hFG : ∀ t ∈ Icc a b, F t ≤ G t)
    (hH : ∀ t ∈ Icc a b, 0 < H t ∧ H t ≤ 1)
    (hθ : ∀ t ∈ Icc a b, |θ t| ≤ 1)
    (hA : ∀ t ∈ Icc a b, ‖A t‖ ≤ M) (hR : ∀ t ∈ Icc a b, ‖R t‖ ≤ H t * M)
    (hsep : ∀ t ∈ Icc a b, Real.exp (-F t) ^ 2 * (‖E t‖ * ‖u t‖) ^ 2 ≤ T₂ t)
    (hcost : ∀ t ∈ Icc a b, Real.exp (-F t) * ‖g t‖ ≤
      2 * ((Real.log (H t)⁻¹) ^ (1 / 4 : ℝ) * H t ^ (-(1 / 32) : ℝ)) * (X t + Y t)) :
    let v := fun t ↦ A t (z t) + R t (g t) + E t (u t)
    let output (J : ℝ → ℝ) (t : ℝ) := (θ t * Real.exp (-J t)) ^ 2 * ‖v t‖ ^ 2
    let mass (J : ℝ → ℝ) (t : ℝ) := Real.exp (-J t) ^ 2 * H t ^ (1 / 2 : ℝ) * ‖g t‖ ^ 2
    let square (J : ℝ → ℝ) (t : ℝ) :=
      θ t ^ 2 * Real.exp (-J t) ^ 2 * H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖z t‖ ^ 2
    let density := fun t ↦ H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)
    IntervalIntegrable (output F) volume a b →
    IntervalIntegrable (mass F) volume a b →
    IntervalIntegrable (square F) volume a b →
    IntervalIntegrable density volume a b →
    IntervalIntegrable T₁ volume a b → IntervalIntegrable T₂ volume a b →
    (∫ t in a..b, square F t) ≤ ∫ t in a..b, C * mass F t + T₁ t →
    (∫ t in a..b, output F t) ≤
        (∫ t in a..b, (48 * M ^ 2 * (C + 1)) * density t + 3 * M ^ 2 * T₁ t + 3 * T₂ t) ∧
      (∫ t in a..b, output G t) ≤
        ∫ t in a..b, (48 * M ^ 2 * (C + 1)) * density t + 3 * M ^ 2 * T₁ t + 3 * T₂ t := by
  intro v output mass square density hv hm hs hd ht₁ ht₂ henergy
  have hfirst := weighted_level_gap_commutator_bound_of_cutoff_operators
    (z := z) (R := R) hab hC hH (fun t _ ↦ (Real.exp_pos (-F t)).le)
    hθ hA hR hsep hcost hv hm hs hd ht₁ ht₂ henergy
  refine ⟨hfirst, ?_⟩
  let q (t : ℝ) := Real.exp (F t - G t)
  have hqC : Continuous q := Real.continuous_exp.comp (hF.sub hG)
  have hq (t : ℝ) (ht : t ∈ Icc a b) : q t ≤ 1 :=
    Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hFG t ht))
  have hq₀ (t : ℝ) : 0 ≤ q t := (Real.exp_pos _).le
  have he (t : ℝ) : Real.exp (-G t) = q t * Real.exp (-F t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hout (t : ℝ) : output G t = q t ^ 2 * output F t := by
    dsimp only [output]
    rw [he t]
    ring
  have hsq (t : ℝ) : square G t = q t ^ 2 * square F t := by
    dsimp only [square]
    rw [he t]
    ring
  have htransfer {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
      (hf₀ : ∀ t ∈ Icc a b, 0 ≤ f t) (hfg : ∀ t, g t = q t ^ 2 * f t) :
      IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) ≤ ∫ t in a..b, f t := by
    have hle (t : ℝ) (ht : t ∈ Icc a b) : g t ≤ f t := by
      rw [hfg]
      exact mul_le_of_le_one_left (hf₀ t ht)
        (by simpa only [one_pow] using pow_le_pow_left₀ (hq₀ t) (hq t ht) 2)
    have hg : IntervalIntegrable g volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hf ⊢
      refine hf.mono_nonneg
        ((hqC.pow 2).aestronglyMeasurable.mul hf.aestronglyMeasurable |>.congr
          (.of_forall fun t ↦ (hfg t).symm)) ?_ ?_
      · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
        rw [hfg]
        exact mul_nonneg (sq_nonneg _) (hf₀ t ht)
      · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
        exact hle t ht
    exact ⟨hg, intervalIntegral.integral_mono_on hab hg hf hle⟩
  obtain ⟨hvG, _⟩ := htransfer hv (fun t _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hout
  obtain ⟨hsG, hsqle⟩ := htransfer hs
    (fun t ht ↦ by
      have hpos := (hH t ht).1
      dsimp only [square]
      positivity) hsq
  let θG := fun t ↦ θ t * q t
  have hθG (t : ℝ) (ht : t ∈ Icc a b) : |θG t| ≤ 1 := by
    rw [show θG t = θ t * q t from rfl, abs_mul, abs_of_nonneg (hq₀ t)]
    simpa only [one_mul] using mul_le_mul (hθ t ht) (hq t ht) (hq₀ t) zero_le_one
  have houtputG : (fun t ↦ (θG t * Real.exp (-F t)) ^ 2 * ‖v t‖ ^ 2) = output G := by
    funext t
    dsimp only [output, θG]
    rw [he t, mul_assoc]
  have henergyG : (fun t ↦ θG t ^ 2 * Real.exp (-F t) ^ 2 *
      H t ^ (1 / 2 : ℝ) * (H t)⁻¹ * ‖z t‖ ^ 2) = square G := by
    funext t
    dsimp only [square, θG]
    rw [he t]
    ring
  have hsecond := weighted_level_gap_commutator_bound_of_cutoff_operators
    (z := z) (R := R) hab hC hH (fun t _ ↦ (Real.exp_pos (-F t)).le)
    hθG hA hR hsep hcost (houtputG.symm ▸ hvG) hm (henergyG.symm ▸ hsG)
    hd ht₁ ht₂ (henergyG.symm ▸ hsqle.trans henergy)
  exact houtputG ▸ hsecond

/-- Reweight an untruncated Fourier commutator represented in (L^2) and
insert the proper kernel at the radius used in the physical test pairs.
The annular inputs and the two time jets of the truncation use the same
physical slice. -/
theorem physical_level_metric_gap_reweight
    {r b a c : ℝ} (hr : 0 < r) {H : ℝ → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ s, 0 < H s) (hsmall : H a ≤ Real.exp (-1))
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    {M : ℝ → ℝ} (hM : ∀ s, 1 ≤ M s) {J : ℝ} {loss : ℕ}
    (hMa : M a ≤ J * ((H a) ^ loss)⁻¹)
    (hBs : ∀ i, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B i) (fun z ↦ M z.1))
    (hgs : ∀ i j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g i j) (fun z ↦ M z.1))
    (hVs : ∀ z, ‖V z‖ ≤ M z.1) (hbs : ∀ s, ‖b‖ ≤ M s)
    {S : Set Space} (hS : IsCompact S) {n d : ℕ} (hd : n + 2 * loss + 15 ≤ 2 * d)
    {D : ℝ} (hD : 0 ≤ D) {levels : Finset ℕ} (hn : levels.card = n)
    {K Δ lo hi A : ℕ → ℝ} (i : ℕ) (hlo : 0 ≤ lo i) (hhi : lo i < hi i)
    {F₀ C : ℝ} {F : ℝ → ℝ} (hF : F₀ ≤ F a)
    (hcap : ∀ j ∈ levels, Δ j ≤ Real.log (H a)⁻¹ / 32)
    {U : Space → ℂ} (vfree : L²) :
    let p := physicalLevelMetricComplement H g (lo i) (hi i)
    let T := levelMidpointTimeDerivative
    let pjet : Fin 3 → ST × Space → ℝ := ![p, T p, T (T p)]
    let u := fun x ↦ (w (a, x) : ℂ)
    let v := fun x ↦ (physicalLevelTimeDerivative w (a, x) : ℂ)
    (∀ j z ξ, ξ ∉ S → pjet j ((a, z), (H a)⁻¹ • ξ) = 0) →
    (∀ (j : Fin 3) (vs : List (Space × Space)), vs.length + (j : ℕ) ≤ 2 →
      (∀ e ∈ vs, e ∈ levelGapKernelDirections) →
      ∀ k ≤ 2 * d, ∀ z ξ, ‖iteratedFDeriv ℝ k
        (fun η ↦ levelGapAmplitudeJet (H a) levelGapRelativePosition
          (levelGapDifferenceAmplitude (H a) r a (pjet j)) vs (z, η)) ξ‖ ≤ D) →
    MemLp (fun ξ ↦ annularTailPlus levels K Δ F₀ C (H a) ξ •
      (japaneseBracket ξ • 𝓕 u ξ)) 2 volume →
    MemLp (fun ξ ↦ annularTailVelocity levels K Δ F₀ C (H a) ξ • 𝓕 v ξ) 2 volume →
    MemLp (fun ξ ↦ annularTailMinus levels K Δ F₀ C (H a) ξ • U ξ) 2 volume →
    let P := physicalLevelOperator B g V b
    let Qfree := fun f ↦ f - physicalLevelKernelTest (physicalLevelWeylKernel (fun _ ↦ 1) p) f
    let free := fun x ↦ ((P (Qfree w) (a, x) - Qfree (P w) (a, x) : ℝ) : ℂ)
    let Q := fun f ↦ f - physicalLevelKernelTest (levelPhysicalCutoffKernels r H g lo hi i) f
    let θ := levelRamp (A i) (Real.sqrt (A i))
    let gap := fun z : ST ↦ θ z.1 * (P (Q w) z - Q (P w) z)
    Integrable free → (𝓕 free =ᵐ[volume] (vfree : Space → ℂ)) →
    norm₂ (fun ξ ↦ weightedLevelTestFourier (physicalLevelWeightedTest F gap) (a, ξ)) ≤
      θ a * Real.exp (-F a) * ‖vfree‖ +
      (3840 * J ^ 2 * (compactFourierDecayConstant d S * D *
        (min (r / 2) 1)⁻¹ ^ (n + 2 * loss + 10)) * weylMomentConstant) * (H a) ^ 3 *
        (annularTailX levels K Δ F₀ C (H a) (𝓕 u) (𝓕 v) +
          annularTailY levels K Δ F₀ C (H a) U) := by
  intro p T pjet u v hsupport hjet hu hv hU P Qfree free Q θ gap hfree hrep
  have hθ : θ a ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmul : (fun x ↦ (θ a * (P (Qfree w) (a, x) - Qfree (P w) (a, x)) : ℝ) : Space → ℂ) =
      θ a • free := by
    funext x
    simp only [free, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  have hsmul : 𝓕 (θ a • free) = θ a • 𝓕 free := by
    funext ξ
    simp only [Real.fourier_eq, Pi.smul_apply, smul_comm _ (θ a), integral_smul]
  have hvlp : MemLp (vfree : Space → ℂ) 2 volume := Lp.memLp vfree
  have hflp : MemLp (𝓕 free) 2 volume := hvlp.ae_eq hrep.symm
  have hfnorm : norm₂ (𝓕 free) = ‖vfree‖ := by
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hrep, Lp.norm_def]
  have hfreeBound : Real.exp (-F a) * norm₂ (𝓕 (θ a • free)) ≤
      θ a * Real.exp (-F a) * ‖vfree‖ := by
    rw [hsmul, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hθ.1, hfnorm]
    rw [← mul_assoc, mul_comm (Real.exp (-F a))]
  have hproper := physical_level_commutator_reweight_of_untruncated (p := p)
    hr (hHp a) hsmall hB hg hV hw hwc
    (contDiff_physicalLevelMetricComplement hH hg (lo i) (hi i))
    (physicalLevelMetricComplement_local_support hH.continuous hHp hc hell hlo hhi)
    (physicalLevelMetricComplement_even H g (lo i) (hi i))
    hM hMa hBs hgs hVs hbs hS hd hD hn hF hθ hcap (U := U)
    (D := θ a * Real.exp (-F a) * ‖vfree‖)
    hsupport hjet hu hv hU
  dsimp only [Qfree] at hmul
  have hb := hproper (by rw [hmul]; exact hfree.smul _)
    (by rw [hmul, hsmul]; exact hflp.const_smul _) (by rwa [hmul])
  rw [fourier_gap_weighted_slice, lpNorm_const_smul, coe_nnNorm,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact hb.2.2

/-- Integrate the reweighting estimate for a compact proper commutator,
retaining both the cutoff-operator contribution and the finitely many
stage costs of the truncation. -/
theorem compact_gap_fourier_sq_le_of_truncation
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    {a b : ℝ} (hab : a ≤ b) (hend : ∀ t > b, ∀ x : Space, f (t, x) = 0)
    {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) {D : ℕ → ℝ}
    {H X Y e u : ℝ → ℝ} (hH : ∀ t ∈ Icc a b, 0 < H t ∧ H t ≤ 1)
    (he : IntervalIntegrable (fun t ↦ e t ^ 2) volume a b)
    (hu : IntervalIntegrable (fun t ↦ u t ^ 2) volume a b)
    (hd : IntervalIntegrable (fun t ↦ H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)) volume a b)
    (heBound : ∀ t ∈ Icc a b, |e t| ≤
      D (sourceActiveLevels B hB t).card * H t ^ 3 * (X t + Y t))
    (hreweight : ∀ t ∈ Icc a b,
      norm₂ (fun ξ ↦ weightedLevelTestFourier f (t, ξ)) ≤ u t + e t) :
    lpNorm (weightedLevelTestFourier f) 2 (sourceTailMeasure a) ^ 2 ≤
      2 * ((∫ t in a..b, u t ^ 2) +
        (∫ t in a..b, (2 * D (sourceActiveLevels B hB t).card ^ 2) *
          (H t ^ (1 / 4 : ℝ) * (X t ^ 2 + Y t ^ 2)))) := by
  obtain ⟨hi, hnorm⟩ := compact_gap_fourier_sq_eq_interval hf hfc hab hend
  obtain ⟨_, htrunc⟩ := integral_gap_truncation_sq_le_quarter_density hB hab hH he hd heBound
  rw [hnorm]
  calc
    _ ≤ ∫ t in a..b, 2 * (u t ^ 2 + e t ^ 2) := by
      apply intervalIntegral.integral_mono_on hab hi ((hu.add he).const_mul _)
      intro t ht
      let p := weightedPhysicalTestSlice (fun z : ST ↦ (f z : ℂ))
        (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero) t
      have hp : (p : Space → ℂ) = fun x ↦ (f (t, x) : ℂ) :=
        funext (weightedPhysicalTestSlice_apply _ _ t)
      have hpl :
          norm₂ (fun ξ ↦ weightedLevelTestFourier f (t, ξ)) =
            norm₂ (fun x : Space ↦ (f (t, x) : ℂ)) := by
        change norm₂ (𝓕 (fun x : Space ↦ (f (t, x) : ℂ))) = _
        simpa only [hp] using
          (memLp_fourier_and_lpNorm_eq p.integrable (p.memLp 2 (by norm_num) volume)).2
      have hle := hreweight t ht
      rw [hpl] at hle
      exact (pow_le_pow_left₀ lpNorm_nonneg hle 2).trans
        (by nlinarith only [sq_nonneg (u t - e t)])
    _ = 2 * ((∫ t in a..b, u t ^ 2) + ∫ t in a..b, e t ^ 2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hu he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right htrunc _) (by norm_num)

/-- Use the physical Hill-row endpoint construction to choose one interval
for both the Hill pairing and the supported Fourier gap commutators. -/
theorem exists_physical_gap_spacetime_window
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    {a₀ R : ℝ} {x₀ : Space} (hstart : ∀ x ∈ tsupport w, a₀ < x.1)
    (hspace : ∀ x ∈ tsupport w, x.2 ∈ Metric.closedBall x₀ R)
    (h δ : ℝ) :
    ∃ p₁ p₂ : 𝓢(ST, ℂ),
      (∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ)) ∧
      (∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
        (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ)) ∧
      ∃ b > a₀, tsupport w ⊆ Ioo a₀ b ×ˢ Metric.closedBall x₀ R ∧
        ∀ t, (t ≤ a₀ ∨ b ≤ t) →
          (WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t) :
            WithLp 2 (L² × L²)) = 0 := by
  obtain ⟨p₁, p₂, hp₁, hp₂⟩ := exists_physical_gap_schwartz_rows hw hwc hB h δ
  obtain ⟨b, hb, hend, hz⟩ :=
    exists_physical_gap_time_endpoints hw hwc hB hstart h δ p₁ p₂ hp₁ hp₂
  exact ⟨p₁, p₂, hp₁, hp₂, b, hb,
    fun x hx ↦ ⟨⟨hstart x hx, hend x hx⟩, hspace x hx⟩, hz⟩

/-- Identify the untruncated gap Fourier slice on the frozen displacement
and transport rows. The velocity contribution has the opposite sign to
the displacement contribution. -/
theorem fourier_physical_level_untruncated_gap_eq_rows
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    {H : ℝ → ℝ} {lo hi c b a : ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ t, 0 < H t)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hV : ContDiff ℝ ∞ V) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) :
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let P := physicalLevelOperator B g V b
    let K := physicalLevelKernelTest k
    let Q := fun f ↦ f - K f
    let K₁ := physicalLevelKernelTest (levelMidpointTimeDerivative k)
    let K₂ := physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
    let F := physicalLevelVelocityCoefficient B b
    let G := physicalLevelDisplacementCoefficient B g V b
    let S := physicalLevelSpatialTransport B
    let Z₁ := fun z ↦ (H a)⁻¹ * w z
    let Z₂ := physicalLevelTimeDerivative w + S w
    let velocity := fun u x ↦ 2 * K₁ u (a, x) + (F (K u) (a, x) - K (F u) (a, x))
    let displacement := fun u x ↦ velocity (fun y ↦ H a * S u y) x -
      H a * (K₂ u (a, x) + F (K₁ u) (a, x) + (G (K u) (a, x) - K (G u) (a, x)))
    𝓕 (fun x ↦ (P (Q w) (a, x) - Q (P w) (a, x) : ℝ) : Space → ℂ) =
      𝓕 (fun x ↦ (displacement Z₁ x - velocity Z₂ x : ℝ) : Space → ℂ) := by
  intro p k P K Q K₁ K₂ F G S Z₁ Z₂ velocity displacement
  have hk : ContDiff ℝ ∞ k :=
    contDiff_physicalLevelMetricWeylKernel contDiff_const hH hHp hg hc hell hlo hhi
  congr 1
  funext x
  exact congrArg Complex.ofReal (physical_level_high_kernel_commutator_rows
    hB hg hV hw hwc hk (hHp a).ne' b a x)

local notation "GapL²" => WithLp 2 (L² × L²)

/-- Integrate the signed physical Hill errors on the compact time window
and express both Hill squares with the normalization of the cutoff
operator energy. -/
theorem integral_physical_gap_hill_energy_le
    {B : Fin 3 → ST → ℝ} {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hB : ∀ k, ContDiff ℝ ∞ (B k))
    {a b h δ γ R : ℝ} (hab : a ≤ b) (hh : 0 < h) (hδ : 0 ≤ δ)
    {A widths : ℕ → ℝ} (ht : ∀ j, 0 < widths j) (i : ℕ)
    (hws : ∀ x ∈ tsupport w, x.1 ∈ Ioo a b)
    (p₁ p₂ : 𝓢(ST, ℂ))
    (hp₁ : ∀ t y, p₁ (t, y) = ((sourceScheduleScale h δ t)⁻¹ * w (t, y) : ℝ))
    (hp₂ : ∀ t y, p₂ (t, y) = (scalarTransport (fun j ↦ B j ∘ levelPhysicalCoordinates)
      (w ∘ levelPhysicalCoordinates) (scalarSliceMap t y) : ℝ))
    (Az AstarQz Bz BQz u : ℝ → GapL²) (p : Fin 4 → ℝ → GapL²)
    (Q Q' Qfast Qslow C Sroot : ℝ → GapL² →L[ℝ] GapL²)
    {J₀ : ℝ → ℝ} (hJ₀ : IntervalIntegrable J₀ volume a b) :
    let H := sourceScheduleScale h δ
    let z := fun t ↦ WithLp.toLp 2 (spacetimeSchwartzSliceL2 p₁ t, spacetimeSchwartzSliceL2 p₂ t)
    let r := levelRamp (A i) R
    let F := smoothLevel γ (δ / 32) A widths i
    let G := smoothLevel γ (δ / 32) A widths (i + 1)
    let W (t : ℝ) := r t ^ 2 * Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ)
    let W' (t : ℝ) := (2 * r t * deriv r t - r t ^ 2 * (2 * deriv F t + δ / 2)) *
      (Real.exp (-2 * F t) * H t ^ (1 / 2 : ℝ))
    let square (J : ℝ → ℝ) (t : ℝ) :=
      (r t * Real.exp (-J t) * H t ^ (-(1 / 4) : ℝ)) ^ 2
    let errors (t : ℝ) :=
      (W t * (H t)⁻¹) * (inner ℝ (z t) (AstarQz t - p 0 t) +
        inner ℝ (z t) (Q t (Az t) - p 1 t) -
        inner ℝ (z t) ((C t).adjoint (C t (z t)) - p 2 t) -
        inner ℝ (z t) ((Sroot t).adjoint (Sroot t (z t)) - p 3 t)) +
      W t * (inner ℝ (z t) (BQz t - Q t (Bz t)) + inner ℝ (z t) (Qslow t (z t)) +
        inner ℝ (u t) (Q t (z t)) + inner ℝ (z t) (Q t (u t))) +
      W' t * inner ℝ (z t) (Q t (z t))
    (∀ t ∈ uIcc a b, HasDerivAt z ((H t)⁻¹ • Az t + u t - Bz t) t) →
    (∀ t ∈ uIcc a b, HasDerivAt Q (Q' t) t) →
    (∀ t ∈ uIcc a b, Q' t (z t) = (H t)⁻¹ • Qfast t (z t) + Qslow t (z t)) →
    (∀ t ∈ uIcc a b, inner ℝ (Az t) (Q t (z t)) = inner ℝ (z t) (AstarQz t)) →
    (∀ t ∈ uIcc a b, inner ℝ (Bz t) (Q t (z t)) = -inner ℝ (z t) (BQz t)) →
    (∀ t ∈ uIcc a b, inner ℝ (z t) (Qfast t (z t) + p 0 t + p 1 t) =
      inner ℝ (z t) (p 2 t + p 3 t)) →
    IntervalIntegrable (fun t ↦ square F t * (‖C t (z t)‖ ^ 2 + ‖Sroot t (z t)‖ ^ 2)) volume a b →
    IntervalIntegrable (fun t ↦ square F t * ‖C t (z t)‖ ^ 2) volume a b →
    IntervalIntegrable (fun t ↦ square G t * ‖C t (z t)‖ ^ 2) volume a b →
    IntervalIntegrable errors volume a b →
    (∀ t ∈ Icc a b, -errors t ≤ J₀ t) →
    ∀ J ∈ ({F, G} : Set (ℝ → ℝ)),
      (∫ t in a..b, r t ^ 2 * Real.exp (-J t) ^ 2 * H t ^ (1 / 2 : ℝ) *
        (H t)⁻¹ * ‖C t (z t)‖ ^ 2) ≤ ∫ t in a..b, J₀ t := by
  intro H z r F G W W' square errors hz hQ hQ' hA hD hp hboth hleft hright herr hbound J hJ
  have ha (y : Space) : (a, y) ∉ tsupport w := fun hy ↦ (lt_irrefl a) (hws _ hy).1
  have hb (y : Space) : (b, y) ∉ tsupport w := fun hy ↦ (lt_irrefl b) (hws _ hy).2
  have hs := integral_physical_gap_neighboring_squares_le hw hB hab hh hδ ht i ha hb
    p₁ p₂ hp₁ hp₂ Az AstarQz Bz BQz u p Q Q' Qfast Qslow C Sroot
    hz hQ hQ' hA hD hp hboth hleft hright herr J hJ
  have heq (t : ℝ) :
      r t ^ 2 * Real.exp (-J t) ^ 2 * H t ^ (1 / 2 : ℝ) *
        (H t)⁻¹ * ‖C t (z t)‖ ^ 2 = square J t * ‖C t (z t)‖ ^ 2 := by
    have hH : 0 < H t := mul_pos hh (Real.exp_pos _)
    have he : Real.exp (-2 * J t) = Real.exp (-J t) ^ 2 := by
      rw [show -2 * J t = -J t + -J t by ring, Real.exp_add, pow_two]
    have h := annular_gap_squared_ramp_div_scale (r t) (J t) (H t) hH
    rw [he] at h
    exact congrArg (fun v : ℝ ↦ v * ‖C t (z t)‖ ^ 2) h
  simp_rw [heq]
  refine hs.trans ?_
  rw [← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_mono_on hab herr.neg hJ₀ hbound

end NLW
