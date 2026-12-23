module

public import NLW.Scalar.LevelCommonRadiusRamp
public import NLW.Scalar.LevelScheduleBadOutput
public import NLW.Scalar.BackwardWaveOutput
public import NLW.Scalar.WeightedLowTemporal

import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.AdjointPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Compact tests and budgets for the scheduled joining inverse -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- On a selected schedule, the actual physical tests at one kernel radius
provide the compact encoding and the two neighboring bad-output bounds. -/
theorem exists_graphJoin_scheduled_midpoint_encoding
    {K width Djet : ℕ → ℝ} {S : Set Space} (hS : IsCompact S)
    {c M Cb δ r : ℝ} (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hδ : 0 ≤ δ) (hr : 0 < r)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hwid : ∀ i, 0 < width i)
    (hDjet : ∀ n, 1 ≤ Djet n) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
    ∀ {A t : ℕ → ℝ} (_ht : ∀ i, 0 < t i) (_hA : ∀ i, 1 ≤ A i)
      (_hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
      (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      {h γ a₀ b R : ℝ} {x₀ xExterior : Space}
      (_hh : 0 < h) (_hh₁ : h ≤ Real.exp (-1)) (_ha₀ : 0 ≤ a₀)
      {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
      (_hB : ∀ i, ContDiff ℝ ∞ (B i)) (_hg : ∀ i j, ContDiff ℝ ∞ (g i j))
      (_hV : ContDiff ℝ ∞ V)
      (_hext : ∀ a x, x ∉ S → ∀ i j, g i j (a, x) = g i j (a, xExterior)),
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    (∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric g a x)) →
    (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j) →
    (∀ (z : ST) (ξ : Space), ∑ i, ∑ j, g i j z * ξ i * ξ j ≤ M ^ 2 * ‖ξ‖ ^ 2) →
    (∀ a ≥ 0, let jet := fun x (k : Fin 3) ↦
        iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric g s x) a
      ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 11), ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k) →
    ∀ v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R),
      let q := physicalLevelTestPairs H A
        (levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width)) v
      let U := weightedLevelTestFourier (physicalLevelOperator B g V b v)
      let Fplus := fun a ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ Cb⁻¹ (a, ξ))
      let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1) (Fplus z.1) (q 0 z.1) z.2
      let Y := fun z : ST ↦ (weightedLevelFrequencyWeight hs t K γ h δ Cb z)⁻¹ • U z
      let F := smoothLevel γ (δ / 32) A t
      ∃ T : ℝ, 0 ≤ T ∧
        (∀ z : ST, (q 0 z.1 z.2).fst = japaneseBracket z.2 • weightedLevelTestFourier v z) ∧
        (∀ a ∉ Icc 0 T, ∀ i, q i a = 0) ∧ (∀ z : ST, z.1 ∉ Icc 0 T → U z = 0) ∧
        (∀ a i, a < A i - Real.sqrt (A i) → q (i + 1) a = 0) ∧
        (∀ a j, MemLp (q j a) 2 volume) ∧ MemLp X 2 (sourceTailMeasure a₀) ∧
        (∀ j, MemLp (fun z : ST ↦ Real.exp (-F j z.1) •
          (q j z.1 z.2 - q (j + 1) z.1 z.2)) 2 (sourceTailMeasure a₀)) ∧
        ∀ a j, a ∈ Icc 0 T → j ≤ N a → 0 < N a →
          let bad := levelBadOutput (levelDelayLog h δ a) (F j a) (Fplus a)
          lpNorm (bad (q j a)) 2 volume + lpNorm (bad (q (j + 1) a)) 2 volume ≤
            C (N a) * H a ^ 3 *
              (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume) := by
  obtain ⟨C, hC, hbad⟩ :=
    exists_physical_level_schedule_bad_output hS hc hM hcM hCb hδ hr hK hKm hwid hDjet
  refine ⟨C, hC, ?_⟩
  intro A t ht hA hgap hs h γ a₀ b R x₀ xExterior hh hh₁ ha₀ B g V hB hg hV hext
    H N htime hell hupp hjet v q U Fplus X Y F
  have hh' : h < 1 := hh₁.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hlo (i : ℕ) : 0 ≤ levelTransitionLo K width i :=
    (half_pos (zero_lt_one.trans_le (hK i))).le.trans
      (levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)).1.le
  have hhi (i : ℕ) : levelTransitionLo K width i < levelTransitionHi K width i :=
    let hb := levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)
    hb.2.1.trans hb.2.2.1
  obtain ⟨T, hT, hfst, hqzero, hUzero, hinactive, hq, hX, hVlevel⟩ :=
    physical_level_midpoint_local_encoding (b := b) (γ := γ) (K := K) (s := Cb⁻¹)
      hs ht (fun i ↦ zero_le_one.trans (hA i)) hδ hh hh' ha₀ hr hB hg hV hc hell _ _ hlo hhi v
  rw [physicalLevelAdjoint_apply] at hUzero
  refine ⟨T, hT, hfst, hqzero, hUzero, hinactive, hq, hX, hVlevel, ?_⟩
  let I := Prod.fst '' tsupport (v : ST → ℝ)
  have hI : IsCompact I := v.property.2.1.image continuous_fst
  let w : weightedLevelCompactTests (I ×ˢ Metric.closedBall x₀ R) :=
    ⟨v, v.property.1, v.property.2.1, fun z hz ↦ ⟨⟨z, hz, rfl⟩, (v.property.2.2 hz).2⟩⟩
  obtain ⟨hu, hus⟩ := physicalLevelOperator_test hB hg hV b v.property.1
  have huc : HasCompactSupport (physicalLevelOperator B g V b v) := v.property.2.1.of_isClosed_subset (isClosed_tsupport _) hus
  intro a j ha hj hn
  let p := weightedPhysicalTestSlice _
    (Complex.ofRealCLM.contDiff.comp hu) (huc.comp_left Complex.ofReal_zero) a
  have hU : MemLp (fun ξ ↦ U (a, ξ)) 2 volume := by
    have hp := (𝓕 p : 𝓢(Space, ℂ)).memLp 2 (by norm_num) volume
    have hp' : (p : Space → ℂ) = fun x ↦ (physicalLevelOperator B g V b v (a, x) : ℂ) :=
      funext (weightedPhysicalTestSlice_apply _ _ a)
    simpa only [SchwartzMap.fourier_coe, hp', U, weightedLevelTestFourier] using hp
  exact hbad ht hA hgap hs hh hh₁ hg hext htime hell hupp hjet hI w a ha.1 _ hU j hj hn

/-- One stage budget can fund each of the two commutator parts, the low
output and the bad-output reconstruction requirement. -/
theorem exists_graphJoin_level_error_budget
    {k C low ramp gap : ℕ → ℝ}
    (hlow : ∀ n, 0 ≤ low n)
    (hramp : ∀ n, 0 ≤ ramp n) (hgap : ∀ n, 0 ≤ gap n) :
    ∃ S : ℕ → ℝ, (∀ i, 1 ≤ S i) ∧
      (∀ i : ℕ, 4 * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 * C (i + 1) ^ 2 ≤ S i) ∧
      ∀ i j, j ≤ i + 1 →
        6 * k j ^ 2 * (low (i + 1) + ramp i + gap i) ≤ S i := by
  let reconstruction (i : ℕ) := 4 * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 * C (i + 1) ^ 2
  let stage (i : ℕ) := low (i + 1) + ramp i + gap i
  let S (i : ℕ) := 1 + reconstruction i + ∑ j ∈ Finset.range (i + 2), 6 * k j ^ 2 * stage i
  have hrec (i : ℕ) : 0 ≤ reconstruction i := by dsimp [reconstruction]; positivity
  have hterm (i j : ℕ) : 0 ≤ 6 * k j ^ 2 * stage i :=
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (add_nonneg (add_nonneg (hlow _) (hramp _)) (hgap _))
  have hsum (i : ℕ) : 0 ≤ ∑ j ∈ Finset.range (i + 2), 6 * k j ^ 2 * stage i :=
    Finset.sum_nonneg fun j _ ↦ hterm i j
  refine ⟨S, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · dsimp only [S]
    linarith only [hrec i, hsum i]
  · change reconstruction i ≤ S i
    dsimp only [S]
    linarith only [hsum i]
  · intro i j hj
    exact (Finset.single_le_sum (fun j _ ↦ hterm i j)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
      (le_add_of_nonneg_left (add_nonneg zero_le_one (hrec i)))

/-- The half-time logarithmic budget gives the shift bound, the
reconstruction bound and the two small error factors at an active stage. -/
theorem graphJoin_level_budget_at_active_stage
    {A t K D S hShift : ℕ → ℝ} {h δ : ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i)
    (hD : 1 ≤ D 0) (hK : ∀ i, 0 ≤ K i) (hS : ∀ i, 1 ≤ S i)
    (hShift_pos : ∀ i, 0 < hShift i) (hA : ∀ i, 4 < A i)
    (hhalf : ∀ i, A i / 2 ≤ A i - Real.sqrt (A i))
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hlog : ∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) <
        levelDelayLog h δ (A i / 2))
    (hcost : ∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)
    {a : ℝ} (ha : 0 < delayedLevelCount A hs a) :
    let n := delayedLevelCount A hs a
    sourceScheduleScale h δ a < hShift (n - 1) ∧
    levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D n ≤ 1 ∧
    0 ≤ delayedLevelError A S h δ n a ∧
    delayedLevelError A S h δ n a ≤ 2 * (10 ^ 6 : ℝ)⁻¹ := by
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ha)
  have hm : i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hs a := by
    rw [sourceActiveLevels_eq_range hs (monotone_smoothStageStart ht hgap), Finset.mem_range]
    change i < delayedLevelCount A hs a
    rw [hi]
    exact Nat.lt_succ_self i
  obtain ⟨_, hshift, hpower, _, hrec, hratio⟩ :=
    level_delay_stage_bounds hh hδ hD (hK i) (hS i) (hShift_pos i)
      (hA i) (hhalf i) (hlog i) (hcost i) (mem_sourceActiveLevels.mp hm)
  dsimp only
  rw [hi, delayedLevelError, Nat.succ_sub_one]
  refine ⟨hshift, hrec, ?_⟩
  have hbase : 0 ≤ S i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) :=
    mul_nonneg (zero_le_one.trans (hS i)) (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _)
  split_ifs with hj
  · exact ⟨add_nonneg hbase (div_nonneg
      (mul_nonneg (zero_le_one.trans (hS i)) (Real.sqrt_nonneg _)) (sq_nonneg _)),
      by linarith only [hpower, hratio hj]⟩
  · exact ⟨add_nonneg hbase le_rfl, by linarith only [hpower]⟩

/-- The delayed error times the squared slice density is integrable on
every active set whenever the two spacetime coordinates belong to (L^2). -/
theorem graphJoin_delayedLevelError_integrableOn
    {A S : ℕ → ℝ} {h δ a₀ : ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {X : ST → WithLp 2 (ℂ × ℂ)} {Y : ST → ℂ}
    (hX : MemLp X 2 (sourceTailMeasure a₀)) (hY : MemLp Y 2 (sourceTailMeasure a₀))
    (hbudget : ∀ a, 0 < delayedLevelCount A hs a →
      0 ≤ delayedLevelError A S h δ (delayedLevelCount A hs a) a ∧
      delayedLevelError A S h δ (delayedLevelCount A hs a) a ≤ 2 * (10 ^ 6 : ℝ)⁻¹)
    (j : ℕ) :
    IntegrableOn (fun a ↦ delayedLevelError A S h δ (delayedLevelCount A hs a) a *
      (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 + lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2))
      {a | max j 1 ≤ delayedLevelCount A hs a} ((volume : Measure ℝ).restrict (Ioi a₀)) := by
  let ν := (volume : Measure ℝ).restrict (Ioi a₀)
  let N := delayedLevelCount A hs
  let active := {a | max j 1 ≤ N a}
  let e := fun a ↦ delayedLevelError A S h δ (N a) a
  let ρ := fun a ↦ lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
    lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2
  have hNm : Measurable N := (monotone_delayedLevelCount hs).measurable
  have hactive : MeasurableSet active := measurableSet_le measurable_const hNm
  have hSm : Measurable (fun a ↦ S (N a - 1)) :=
    (measurable_of_countable (fun n : ℕ ↦ S (n - 1))).comp hNm
  have hAm : Measurable (fun a ↦ A (N a - 1)) :=
    (measurable_of_countable (fun n : ℕ ↦ A (n - 1))).comp hNm
  have hHm : Measurable (sourceScheduleScale h δ) :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hLm : Measurable (levelDelayLog h δ) := by
    exact Real.measurable_log.comp hHm.inv
  have hem : Measurable e := by
    unfold e delayedLevelError
    exact (hSm.mul (hHm.pow_const _)).add
      (((hSm.mul (Real.continuous_sqrt.measurable.comp hLm)).div
        ((Real.continuous_sqrt.measurable.comp hAm).pow_const (2 : ℕ))).ite
          (measurableSet_le measurable_id hAm) measurable_const)
  have hρ : Integrable ρ (ν.restrict active) :=
    ((integrable_lpNorm_two_sq_and_integral_eq hX).1.add
      (integrable_lpNorm_two_sq_and_integral_eq hY).1).restrict
  refine (hρ.const_mul (2 * (10 ^ 6 : ℝ)⁻¹)).mono_nonneg
    (hem.aestronglyMeasurable.mul hρ.aestronglyMeasurable) ?_ ?_
  · filter_upwards [ae_restrict_mem (μ := ν) hactive] with a ha
    have hn : 0 < N a := Nat.zero_lt_one.trans_le ((le_max_right j 1).trans ha)
    exact mul_nonneg (hbudget a hn).1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · filter_upwards [ae_restrict_mem (μ := ν) hactive] with a ha
    have hn : 0 < N a := Nat.zero_lt_one.trans_le ((le_max_right j 1).trans ha)
    exact mul_le_mul_of_nonneg_right (hbudget a hn).2 (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Combine force, gap, ramp and low-output estimates in squared norm.
The coefficient of the force depends only on the coercivity and force
constants. The other three squared contributions use their common density. -/
theorem graphJoin_level_sq_le_of_component_integrals
    {μ : Measure ℝ} {B k L Y force gap ramp low : ℝ}
    {eGap eRamp eLow error : ℝ → ℝ}
    (hB : 0 ≤ B) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hcoercive : B ≤ k * (force + gap + ramp + low)) (hforce : force ≤ L * Y)
    (hg : Integrable eGap μ) (hr : Integrable eRamp μ) (hl : Integrable eLow μ)
    (he : Integrable error μ)
    (hgap : gap ^ 2 ≤ ∫ a, eGap a ∂μ) (hramp : ramp ^ 2 ≤ ∫ a, eRamp a ∂μ)
    (hlow : low ^ 2 ≤ ∫ a, eLow a ∂μ)
    (hbudget : ∀ᵐ a ∂μ, 6 * k ^ 2 * (eGap a + eRamp a + eLow a) ≤ error a) :
    B ^ 2 ≤ levelTestReconstructionConstant k L ^ 2 * Y ^ 2 + ∫ a, error a ∂μ := by
  have hcoercive' : B ≤ k * (force + gap + 0 + ramp + 0 + low) := by
    simpa only [add_zero] using hcoercive
  have hsq := level_test_sq_le_of_component_norms hB hk hL hcoercive' hforce
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hsq
  have hcost :
      6 * k ^ 2 * (gap ^ 2 + ramp ^ 2 + low ^ 2) ≤ ∫ a, error a ∂μ := by
    calc
      _ ≤ 6 * k ^ 2 * ((∫ a, eGap a ∂μ) + (∫ a, eRamp a ∂μ) + (∫ a, eLow a ∂μ)) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hgap hramp) hlow)
          (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = ∫ a, 6 * k ^ 2 * (eGap a + eRamp a + eLow a) ∂μ := by
        rw [integral_const_mul]
        have hsum := (integral_add (hg.add hr) hl).trans
          (congrArg (fun z : ℝ ↦ z + ∫ a, eLow a ∂μ) (integral_add hg hr))
        exact congrArg (fun z : ℝ ↦ 6 * k ^ 2 * z) hsum.symm
      _ ≤ _ := integral_mono_ae (((hg.add hr).add hl).const_mul _) he hbudget
  exact hsq.trans (add_le_add_right hcost _)

/-- The reconstruction coefficient built from the coercivity and forcing
constants meets the lower bound required by the delayed scheduler. -/
theorem one_le_graphJoin_level_reconstruction_constant (k L : ℝ) :
    1 ≤ levelTestReconstructionConstant k L :=
  le_max_left _ _

/-- The stage budget absorbs the annular-gap, low-output and ramp densities.
The low-output power and the separated part of the ramp both fit under
the quarter power, while the time derivative cost uses the ramp denominator. -/
theorem graphJoin_level_error_density_le
    {A S : ℕ → ℝ} {h δ a k gap low ramp ρ : ℝ} {n : ℕ}
    (hH : 0 < sourceScheduleScale h δ a) (hH₁ : sourceScheduleScale h δ a ≤ 1)
    (hlow : 0 ≤ low) (hramp : 0 ≤ ramp) (hgap : 0 ≤ gap) (hρ : 0 ≤ ρ)
    (hbudget : 6 * k ^ 2 * (low + ramp + gap) ≤ S (n - 1)) :
    let H := sourceScheduleScale h δ a
    let L := levelDelayLog h δ a
    let rate := if a ≤ A (n - 1) then Real.sqrt L / (Real.sqrt (A (n - 1))) ^ 2 else 0
    6 * k ^ 2 * (gap * H ^ (1 / 4 : ℝ) + low * H ^ (6 : ℕ) +
      ramp * (H ^ (6 : ℕ) + rate)) * ρ ≤ delayedLevelError A S h δ n a * ρ := by
  intro H L rate
  have hpow : H ^ (6 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hrate : 0 ≤ rate := by
    dsimp only [rate]
    split_ifs
    · exact div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hquarter : 0 ≤ H ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.le _
  have hcost :
      gap * H ^ (1 / 4 : ℝ) + low * H ^ (6 : ℕ) + ramp * (H ^ (6 : ℕ) + rate) ≤
        (low + ramp + gap) * (H ^ (1 / 4 : ℝ) + rate) := by
    have hl := mul_le_mul_of_nonneg_left hpow hlow
    have hr := mul_le_mul_of_nonneg_left (add_le_add_right hpow rate) hramp
    have he := mul_nonneg (add_nonneg hlow hgap) hrate
    linarith only [hl, hr, he]
  apply mul_le_mul_of_nonneg_right _ hρ
  calc
    _ ≤ (6 * k ^ 2 * (low + ramp + gap)) * (H ^ (1 / 4 : ℝ) + rate) := by
      rw [mul_assoc (6 * k ^ 2) (low + ramp + gap)]
      exact mul_le_mul_of_nonneg_left hcost (mul_nonneg (by norm_num) (sq_nonneg _))
    _ ≤ S (n - 1) * (H ^ (1 / 4 : ℝ) + rate) :=
      mul_le_mul_of_nonneg_right hbudget (add_nonneg hquarter hrate)
    _ = delayedLevelError A S h δ n a := by
      unfold rate delayedLevelError
      split_ifs <;> ring

/-- The scheduled test Fourier profile agrees with the spatial profile in
the joining branch. The frequency argument is in cycles per unit length. -/
theorem weightedLevelTestFourier_eq_backwardWaveSpatialFourier (v : ST → ℝ) :
    weightedLevelTestFourier v = backwardWaveSpatialFourier (fun z ↦ (v z : ℂ)) := rfl

private theorem lpNorm_graphJoin_compact_test_eq_fourier
    {w : ST → ℝ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (a₀ : ℝ) :
    lpNorm (weightedLevelTestFourier w) 2 (sourceTailMeasure a₀) =
      lpNorm (fun z ↦ (w z : ℂ)) 2 (sourceTailMeasure a₀) := by
  let v : ST → ℂ := fun z ↦ w z
  have hvs : ContDiff ℝ ∞ v := Complex.ofRealCLM.contDiff.comp hw
  have hvc : HasCompactSupport v := hwc.comp_left Complex.ofReal_zero
  have hv : MemLp v 2 (sourceTailMeasure a₀) := by
    have hm : MemLp v 2 (volume : Measure ST) := hvs.continuous.memLp_of_hasCompactSupport hvc
    apply hm.mono_measure
    rw [sourceTailMeasure, Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hmem := memLp_weighted_spatial_fourier_wave hvs hvc a₀
    (w := fun _ ↦ 1) measurable_const continuousOn_const (j := 0) (by norm_num)
  have hmeasure : backwardSourceMeasure a₀ = sourceTailMeasure a₀ := by
    rw [backwardSourceMeasure, sourceTailMeasure, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ]
  have hF : MemLp (weightedLevelTestFourier w) 2 (sourceTailMeasure a₀) := by
    change MemLp (fun z : ST ↦ 𝓕 (fun x ↦ v (z.1, x)) z.2) 2 (sourceTailMeasure a₀)
    simpa only [hmeasure, zpow_zero, mul_one, one_smul] using hmem
  have hslice (a : ℝ) :
      lpNorm (fun ξ ↦ weightedLevelTestFourier w (a, ξ)) 2 volume =
        lpNorm (fun x ↦ v (a, x)) 2 volume := by
    let p := weightedPhysicalTestSlice v hvs hvc a
    have hp : (p : Space → ℂ) = fun x ↦ v (a, x) :=
      funext (weightedPhysicalTestSlice_apply hvs hvc a)
    simpa only [hp, weightedLevelTestFourier, v] using
      (memLp_fourier_and_lpNorm_eq p.integrable (p.memLp 2 (by norm_num) volume)).2
  have hsq :
      lpNorm (weightedLevelTestFourier w) 2 (sourceTailMeasure a₀) ^ 2 =
        lpNorm v 2 (sourceTailMeasure a₀) ^ 2 := by
    let μ := (volume : Measure ℝ).restrict (Ioi a₀)
    calc
      _ = ‖hF.toLp (weightedLevelTestFourier w)‖ ^ 2 :=
        congrArg (fun x : ℝ ↦ x ^ 2) (Lp.norm_toLp _ hF).symm
      _ = ∫ a, lpNorm (fun ξ ↦ weightedLevelTestFourier w (a, ξ)) 2 volume ^ 2 ∂μ :=
        (integrable_lpNorm_two_sq_and_integral_eq hF).2.symm
      _ = ∫ a, lpNorm (fun x ↦ v (a, x)) 2 volume ^ 2 ∂μ :=
        integral_congr_ae (.of_forall fun a ↦ congrArg (fun x : ℝ ↦ x ^ 2) (hslice a))
      _ = ‖hv.toLp v‖ ^ 2 := (integrable_lpNorm_two_sq_and_integral_eq hv).2
      _ = _ := congrArg (fun x : ℝ ↦ x ^ 2) (Lp.norm_toLp _ hv)
  exact le_antisymm (le_of_sq_le_sq hsq.le lpNorm_nonneg)
    (le_of_sq_le_sq hsq.ge lpNorm_nonneg)

/-- The squared norm bound from the common-radius ramp estimate can be
used directly in the Fourier forcing norm. This applies to the difference
of the two ramp commutators with the level's own weight. -/
theorem graphJoin_commonRadiusRamp_fourier_norm
    {A K width : ℕ → ℝ} {H : ℝ → ℝ} {T : Set ℝ}
    {r a₀ R c b : ℝ} {x₀ : Space}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hK : ∀ i, 0 < K i) (hwidth : ∀ i, 0 < width i)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R)
    {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (j : ℕ) :
    let k := levelPhysicalCutoffKernels r H g (levelTransitionLo K width) (levelTransitionHi K width)
    let ramp := fun i ↦ physicalLevelKernelRampCommutator (A i) (Real.sqrt (A i)) B g V b (k i) w
    let part := (if j = 0 then 0 else ramp (j - 1)) - ramp j
    lpNorm (weightedLevelTestFourier (physicalLevelWeightedTest F part)) 2 (sourceTailMeasure a₀) =
      lpNorm (fun z : ST ↦ Real.exp (-F z.1) • (part z : ℂ)) 2 (sourceTailMeasure a₀) := by
  intro k ramp part
  have htest (i : ℕ) : ContDiff ℝ ∞ (ramp i) ∧ HasCompactSupport (ramp i) := by
    rw [show ramp i = _ from physicalLevelKernelRampCommutator_levelPhysicalCutoffKernels
      r (A i) (Real.sqrt (A i)) H g _ _ i B V b w]
    have hbounds := levelTransition_bounds (hK i) (hwidth i)
    obtain ⟨hsmooth, hsupport⟩ := physicalLevelRampCommutator_test hr hT hH hHp hg hc hell
      ((half_pos (hK i)).le.trans hbounds.1.le) (hbounds.2.1.trans hbounds.2.2.1)
      hB hV hw hwc hws
    exact ⟨hsmooth, (hT.prod (isCompact_closedBall _ _)).of_isClosed_subset
      (isClosed_tsupport _) hsupport⟩
  have hpart : ContDiff ℝ ∞ part ∧ HasCompactSupport part := by
    by_cases hj : j = 0
    · have heq : part = fun z ↦ -ramp 0 z := by
        funext z
        simp only [part, hj, ite_true, zero_sub, Pi.neg_apply]
      rw [heq]
      exact ⟨(htest 0).1.neg, (htest 0).2.neg⟩
    · have heq : part = fun z ↦ ramp (j - 1) z - ramp j z := by simp [part, hj, Pi.sub_def]
      rw [heq]
      exact ⟨(htest (j - 1)).1.sub (htest j).1, (htest (j - 1)).2.sub (htest j).2⟩
  have hs : ContDiff ℝ ∞ (physicalLevelWeightedTest F part) :=
    (hF.neg.exp.comp contDiff_fst).mul hpart.1
  have hcomp : HasCompactSupport (physicalLevelWeightedTest F part) :=
    hpart.2.mul_left
  simpa only [physicalLevelWeightedTest, Complex.real_smul, Complex.ofReal_mul] using
    lpNorm_graphJoin_compact_test_eq_fourier hs hcomp a₀

private theorem graphJoin_fderiv_ofReal {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (q e : ST) :
    fderiv ℝ (fun x ↦ (f x : ℂ)) q e = (fderiv ℝ f q e : ℂ) :=
  congrArg (fun D : ST →L[ℝ] ℂ ↦ D e)
    ((Complex.ofRealCLM.hasFDerivAt.comp q
      (hf.differentiable (by simp) q).hasFDerivAt).fderiv)

private theorem graphJoin_fderiv_coordinates {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ST → E} (hf : ContDiff ℝ ∞ f)
    (q e : ScalarCoordinates 3) :
    fderiv ℝ (f ∘ levelPhysicalCoordinates) q e =
      fderiv ℝ f (levelPhysicalCoordinates q) (levelPhysicalCoordinates e) :=
  congrArg (fun D : ScalarCoordinates 3 →L[ℝ] E ↦ D e)
    (((hf.differentiable (by simp) (levelPhysicalCoordinates q)).hasFDerivAt.comp q
      levelPhysicalCoordinates.toContinuousLinearMap.hasFDerivAt).fderiv)

private theorem graphJoin_coordinates_space (i : Fin 3) :
    levelPhysicalCoordinates (scalarSpatialDirection i) = (0, EuclideanSpace.single i 1) := by
  unfold levelPhysicalCoordinates scalarSpatialDirection
  rfl

private theorem graphJoin_coordinates_time :
    levelPhysicalCoordinates (1, 0) = (1, 0) := by
  unfold levelPhysicalCoordinates
  simp

private theorem graphJoin_shifted_transport_comp
    {B : ST → Space} (hB : ContDiff ℝ ∞ B) (b : ℝ)
    {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) :
    let e := levelPhysicalCoordinates
    let c := backwardHalfDivergenceShift B (-b)
    let S := fun w : ScalarCoordinates 3 → ℝ ↦
      scalarTransport (fun i q ↦ B (e q) i) w + b • w
    backwardShiftedTransport B c (fun z ↦ (f z : ℂ)) ∘ e =
      fun q ↦ (S (f ∘ e) q : ℂ) := by
  intro e c S
  funext q
  let z := e q
  have hb (i : Fin 3) : ContDiff ℝ ∞ (fun x ↦ B x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hB
  have hsum : ∑ i : Fin 3, B z i • EuclideanSpace.single i (1 : ℝ) = B z := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (B z)
  have hdecomp : (1, B z) = (1, 0) + ∑ i : Fin 3, B z i • ((0, EuclideanSpace.single i 1) : ST) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
        add_zero]
    · simpa only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add] using hsum.symm
  have hd (i : Fin 3) :
      fderiv ℝ (fun x ↦ B x i) z (0, EuclideanSpace.single i 1) =
        (fderiv ℝ B z (0, EuclideanSpace.single i 1)) i := by
    exact congrArg (fun D : ST →L[ℝ] ℝ ↦ D (0, EuclideanSpace.single i 1))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
        (hB.differentiable (by simp) z).hasFDerivAt).fderiv)
  change backwardShiftedTransport B c (fun x ↦ (f x : ℂ)) z =
    Complex.ofReal (scalarTransport (fun i ↦ (fun x ↦ B x i) ∘ e) (f ∘ e) q + b * f z)
  rw [scalarTransport_apply (fun i ↦ ((hb i).comp e.contDiff).differentiable (by simp) q)
    ((hf.comp e.contDiff).differentiable (by simp) q)]
  change _ = Complex.ofReal ((fderiv ℝ (f ∘ levelPhysicalCoordinates) q (1, 0) +
      (∑ i : Fin 3, B z i • fderiv ℝ (f ∘ e) q (scalarSpatialDirection i)) +
      ((∑ i : Fin 3, fderiv ℝ ((fun x ↦ B x i) ∘ e) q (scalarSpatialDirection i)) / 2) • f z)
      + b * f z)
  have hcoords (i : Fin 3) : fderiv ℝ (f ∘ e) q (scalarSpatialDirection i) =
      fderiv ℝ f z (0, EuclideanSpace.single i 1) := by
    rw [graphJoin_fderiv_coordinates hf, graphJoin_coordinates_space]
  have hcoeff (i : Fin 3) : fderiv ℝ ((fun x ↦ B x i) ∘ e) q (scalarSpatialDirection i) =
      (fderiv ℝ B z (0, EuclideanSpace.single i 1)) i := by
    rw [graphJoin_fderiv_coordinates (hb i), graphJoin_coordinates_space, hd i]
  rw [backwardShiftedTransport, graphJoin_fderiv_ofReal hf, hdecomp,
    graphJoin_fderiv_coordinates hf, graphJoin_coordinates_time]
  simp only [map_add, map_sum, map_smul, hcoords, hcoeff]
  simp only [c, backwardHalfDivergenceShift, sub_neg_eq_add, Complex.real_smul,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, smul_eq_mul]
  congr 1
  ring

/-- The signed compact-test adjoint uses (D+b), the transpose shift of
(D-b), with the metric and potential unchanged. -/
theorem weightedLevelWaveAdjoint_eq_physicalLevelOperator
    {Ω : Set ST} {B : ST → Space} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (b : ℝ)
    (w : weightedLevelCompactTests Ω) :
    weightedLevelWaveAdjoint (V := V) Ω hB (contDiff_backwardHalfDivergenceShift hB (-b)) hg w =
      physicalLevelOperator (fun i z ↦ B z i) g V b w := by
  let e := levelPhysicalCoordinates
  let c := backwardHalfDivergenceShift B (-b)
  let u : ST → ℝ := w
  let t : ST → ℝ := fun z ↦ fderiv ℝ u z (1, B z) + c z * u z
  let S := fun f : ScalarCoordinates 3 → ℝ ↦
    scalarTransport (fun i q ↦ B (e q) i) f + b • f
  have hu : ContDiff ℝ ∞ u := w.property.1
  have ht : ContDiff ℝ ∞ t :=
    ((hu.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hB)).add
      ((contDiff_backwardHalfDivergenceShift hB (-b)).mul hu)
  have hfirst : backwardShiftedTransport B c (fun z ↦ (u z : ℂ)) = fun z ↦ (t z : ℂ) := by
    funext z
    simp only [backwardShiftedTransport, graphJoin_fderiv_ofReal hu,
      t, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
  have htcoord : t ∘ e = S (u ∘ e) := by
    funext q
    have heq := congrFun (graphJoin_shifted_transport_comp hB b hu) q
    rw [hfirst] at heq
    exact Complex.ofReal_injective heq
  have hsecond (q : ScalarCoordinates 3) :
      backwardShiftedTransport B c (backwardShiftedTransport B c (fun z ↦ (u z : ℂ))) (e q) =
        (S (S (u ∘ e)) q : ℂ) := by
    rw [hfirst]
    have heq := congrFun (graphJoin_shifted_transport_comp hB b ht) q
    change _ = _ at heq
    rw [show S (S (u ∘ e)) = S (t ∘ e) from congrArg S htcoord.symm]
    exact heq
  have hflux (i : Fin 3) :
      ContDiff ℝ ∞ (fun z ↦ ∑ j, g i j z * fderiv ℝ u z (0, EuclideanSpace.single j 1)) :=
    ContDiff.sum fun j _ ↦ (hg i j).mul
      ((w.property.1.fderiv_right (by simp)).clm_apply contDiff_const)
  have hdiv (i : Fin 3) (q : ScalarCoordinates 3) :
      fderiv ℝ (fun z ↦ ∑ j, g i j z • fderiv ℝ (fun x ↦ (u x : ℂ)) z
        (0, EuclideanSpace.single j 1)) (e q) (0, EuclideanSpace.single i 1) =
      (fderiv ℝ (∑ j, (g i j ∘ e) • fun x ↦ fderiv ℝ (u ∘ e) x (scalarSpatialDirection j))
        q (scalarSpatialDirection i) : ℂ) := by
    have hcomplex : (fun z ↦ ∑ j, g i j z • fderiv ℝ (fun x ↦ (u x : ℂ)) z
        (0, EuclideanSpace.single j 1)) =
        fun z ↦ (↑(∑ j, g i j z * fderiv ℝ u z (0, EuclideanSpace.single j 1)) : ℂ) := by
      funext z
      simp only [graphJoin_fderiv_ofReal hu, Complex.real_smul, Complex.ofReal_sum,
        Complex.ofReal_mul]
    have hreal : (∑ j, (g i j ∘ e) • fun x ↦ fderiv ℝ (u ∘ e) x (scalarSpatialDirection j)) =
        (fun z ↦ ∑ j, g i j z * fderiv ℝ u z (0, EuclideanSpace.single j 1)) ∘ e := by
      funext x
      simp only [Finset.sum_apply, Pi.mul_apply, smul_eq_mul, Function.comp_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [graphJoin_fderiv_coordinates hu, graphJoin_coordinates_space]
    rw [hcomplex, hreal, graphJoin_fderiv_ofReal (hflux i), graphJoin_fderiv_coordinates (hflux i)]
    rw [graphJoin_coordinates_space]
  funext z
  obtain ⟨q, rfl⟩ := e.surjective z
  apply Complex.ofReal_injective
  rw [weightedLevelWaveAdjoint_apply]
  change backwardTestWave B c g (fun z ↦ (u z : ℂ)) (e q) + V (e q) • (u (e q) : ℂ) =
    Complex.ofReal (scalarShiftedOperator (fun i q ↦ B (e q) i)
      (fun i j ↦ g i j ∘ e) (V ∘ e) b (u ∘ e) (e.symm (e q)))
  rw [backwardTestWave, hsecond]
  rw [e.symm_apply_apply]
  have hdivsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl
    (fun i _ ↦ hdiv i q)
  rw [hdivsum]
  simp only [scalarShiftedOperator, scalarDivergenceOperator, Pi.add_apply, Pi.neg_apply,
    Finset.sum_apply, Pi.smul_apply, Function.comp_apply, Complex.real_smul, Complex.ofReal_add,
    Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul, Pi.mul_apply,
    sub_eq_add_neg, S]

end NLW
