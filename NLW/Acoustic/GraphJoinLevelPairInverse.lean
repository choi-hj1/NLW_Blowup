module

public import NLW.Acoustic.GraphJoinScheduledInverse
public import NLW.Scalar.LevelStartGapCoercivity
public import NLW.Scalar.WeightedTemporalJoinError

import NLW.Acoustic.GraphJoinFirstCutoff
import NLW.Scalar.LevelCommonScheduleSource
import NLW.Scalar.LevelGrowingLowOutput
import all NLW.Scalar.LevelCommonRadiusRamp
import all NLW.Scalar.LevelCutoffOperatorBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weighted inverse on the common graph-joining schedule -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)

/-- The scheduler's logarithmic budget enforces the smaller of any two
strict scale thresholds on the entire closed ramp-start half-line. -/
theorem graphJoin_scale_pair_lt_of_half_log
    {A : ℕ → ℝ} {h δ η ε a : ℝ} {i : ℕ}
    (hh : 0 < h) (hδ : 0 < δ) (hη : 0 < η) (hε : 0 < ε)
    (hA : 4 < A i)
    (hlog : Real.log (1 / min η ε) < levelDelayLog h δ (A i / 2))
    (ha : A i - Real.sqrt (A i) ≤ a) :
    sourceScheduleScale h δ a < η ∧ sourceScheduleScale h δ a < ε := by
  have hs := sourceScheduleScale_lt_of_ramp_start hh hδ.le (lt_min hη hε) hA hlog ha
  exact ⟨hs.trans_le (min_le_left _ _), hs.trans_le (min_le_right _ _)⟩

/-- One initial scale meets the compact-test scale cap and the stage-zero
reconstruction budget for a coefficient chosen before the start schedule. -/
theorem exists_graphJoin_level_initial_scale (D : ℕ → ℝ) (δ : ℝ)
    {h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ h, 0 < h ∧ h < h₀ ∧ h ≤ Real.exp (-1) ∧ h < 1 ∧
      (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 := by
  obtain ⟨h, hh, hcap, hOne, hzero⟩ :=
    exists_level_delay_initial_scale D δ (lt_min hh₀ (Real.exp_pos (-1)))
  exact ⟨h, hh, hcap.trans_le (min_le_left _ _), hcap.le.trans (min_le_right _ _), hOne, hzero⟩

/-- A late start enforces any fixed positive stage-zero source threshold.
The choice leaves all activation times and centers intact. -/
theorem exists_graphJoin_level_tail {h δ ε : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hε : 0 < ε) (aRequested : ℝ) :
    ∃ a₀ ≥ max aRequested 0, ∀ a ≥ a₀, sourceScheduleScale h δ a ≤ ε := by
  let a₀ := max (max aRequested 0) ((Real.log h - Real.log ε) / δ)
  refine ⟨a₀, le_max_left _ _, fun a ha ↦ ?_⟩
  have htime := (div_le_iff₀ hδ).mp ((le_max_right (max aRequested 0) _).trans ha)
  unfold sourceScheduleScale
  conv_lhs => rw [← Real.exp_log hh, ← Real.exp_add]
  exact (Real.exp_le_exp.mpr (show Real.log h + -δ * a ≤ Real.log ε by linarith only [htime])).trans_eq
    (Real.exp_log hε)

/-- The angular delay budget implies the cycle-frequency budget on the very
same ramp half-centers, with the reconstruction and shift terms preserved. -/
theorem graphJoin_cycle_half_log_of_angular
    {n A D S shift : ℕ → ℝ} {h δ : ℝ} (hn : ∀ i, 0 ≤ n i)
    (hlog : ∀ i, max (max (n i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / shift i)) (4 * Real.log (10 ^ 6 * S i))) <
        levelDelayLog h δ (A i / 2)) (i : ℕ) :
    max (max ((n i / (2 * Real.pi)) ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / shift i)) (4 * Real.log (10 ^ 6 * S i))) <
        levelDelayLog h δ (A i / 2) := by
  have htwoPi : 1 ≤ 2 * Real.pi := by linarith only [Real.one_le_pi_div_two]
  have hn' : n i / (2 * Real.pi) ≤ n i := div_le_self (hn i) htwoPi
  have hp := pow_le_pow_left₀ (div_nonneg (hn i) (zero_le_one.trans htwoPi)) hn' 16
  exact (max_le_max (max_le_max hp le_rfl) le_rfl).trans_lt (hlog i)

/-- The two squared slice norms of the compact encoding give an integrable
density on the same time tail. -/
theorem graphJoin_integrable_slice_density
    {a₀ : ℝ} {X : ST → WithLp 2 (ℂ × ℂ)} {Y : ST → ℂ}
    (hX : MemLp X 2 (sourceTailMeasure a₀)) (hY : MemLp Y 2 (sourceTailMeasure a₀)) :
    Integrable (fun a ↦ lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
      lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) (ν[a₀]) :=
  (integrable_lpNorm_two_sq_and_integral_eq hX).1.add
    (integrable_lpNorm_two_sq_and_integral_eq hY).1

private theorem delayedLevelError_eq_mul {A S : ℕ → ℝ} {h δ a : ℝ} {n : ℕ} :
    delayedLevelError A S h δ n a = S (n - 1) *
      (sourceScheduleScale h δ a ^ (1 / 4 : ℝ) +
        if a ≤ A (n - 1) then
          Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A (n - 1))) ^ 2 else 0) := by
  unfold delayedLevelError
  split_ifs <;> ring

/-- A common budget absorbs the low-output and quarter-power annular
densities together with a ramp already expressed as a delayed budget. -/
theorem graphJoin_level_error_density_le_with_ramp_budget
    {A S ramp : ℕ → ℝ} {h δ a k gap low ρ : ℝ} {n : ℕ}
    (hH : 0 < sourceScheduleScale h δ a) (hH₁ : sourceScheduleScale h δ a ≤ 1)
    (hlow : 0 ≤ low) (hgap : 0 ≤ gap) (hρ : 0 ≤ ρ)
    (hbudget : 6 * k ^ 2 * (low + ramp (n - 1) + gap) ≤ S (n - 1)) :
    let H := sourceScheduleScale h δ a
    6 * k ^ 2 * (gap * H ^ (1 / 4 : ℝ) * ρ +
      delayedLevelError A ramp h δ n a * ρ + low * H ^ (6 : ℕ) * ρ) ≤
      delayedLevelError A S h δ n a * ρ := by
  intro H
  let rate := if a ≤ A (n - 1) then
    Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A (n - 1))) ^ 2 else 0
  have hrate : 0 ≤ rate := by
    dsimp only [rate]
    split_ifs
    · exact div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
    · exact le_rfl
  have hpow : H ^ (6 : ℕ) ≤ H ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hH hH₁ (by norm_num)
  have hquarter : 0 ≤ H ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.le _
  rw [delayedLevelError_eq_mul, delayedLevelError_eq_mul]
  change 6 * k ^ 2 * (gap * H ^ (1 / 4 : ℝ) * ρ +
    ramp (n - 1) * (H ^ (1 / 4 : ℝ) + rate) * ρ + low * H ^ (6 : ℕ) * ρ) ≤
    S (n - 1) * (H ^ (1 / 4 : ℝ) + rate) * ρ
  have hcomponents :
      gap * H ^ (1 / 4 : ℝ) + ramp (n - 1) * (H ^ (1 / 4 : ℝ) + rate) + low * H ^ (6 : ℕ) ≤
        (low + ramp (n - 1) + gap) * (H ^ (1 / 4 : ℝ) + rate) := by
    have hlo := mul_le_mul_of_nonneg_left hpow hlow
    have hrem := mul_nonneg (add_nonneg hlow hgap) hrate
    linarith only [hlo, hrem]
  calc
    _ = 6 * k ^ 2 * (gap * H ^ (1 / 4 : ℝ) +
      ramp (n - 1) * (H ^ (1 / 4 : ℝ) + rate) + low * H ^ (6 : ℕ)) * ρ := by ring
    _ ≤ (6 * k ^ 2) * ((low + ramp (n - 1) + gap) *
        (H ^ (1 / 4 : ℝ) + rate)) * ρ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcomponents (by positivity : 0 ≤ 6 * k ^ 2)) hρ
    _ = (6 * k ^ 2 * (low + ramp (n - 1) + gap)) * (H ^ (1 / 4 : ℝ) + rate) * ρ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hbudget (add_nonneg hquarter hrate)) hρ

/-- The delayed density controls the squared level estimate when the annular,
ramp and low-output norms have their respective local squared bounds. -/
theorem graphJoin_level_sq_le_of_delayed_ramp
    {A S low ramp gap : ℕ → ℝ} {h δ a₀ : ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    {X : ST → WithLp 2 (ℂ × ℂ)} {Y : ST → ℂ}
    (hX : MemLp X 2 (sourceTailMeasure a₀)) (hY : MemLp Y 2 (sourceTailMeasure a₀))
    (hbudget : ∀ a, 0 < delayedLevelCount A hs a →
      0 ≤ delayedLevelError A S h δ (delayedLevelCount A hs a) a ∧
      delayedLevelError A S h δ (delayedLevelCount A hs a) a ≤ 2 * (10 ^ 6 : ℝ)⁻¹)
    (hlow : ∀ i, 0 ≤ low i) (hramp : ∀ i, 0 ≤ ramp i) (hgap : ∀ i, 0 ≤ gap i)
    (j : ℕ) {B k L force G R Q : ℝ}
    (hB : 0 ≤ B) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hstage : ∀ i, j ≤ i + 1 → 6 * k ^ 2 * (low (i + 1) + ramp i + gap i) ≤ S i)
    (hcoercive : B ≤ k * (force + G + R + Q))
    (hforce : force ≤ L * lpNorm Y 2 (sourceTailMeasure a₀)) :
    let N := delayedLevelCount A hs
    let H := sourceScheduleScale h δ
    let ρ := fun a ↦ lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
      lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2
    let μ := (ν[a₀]).restrict {a | max j 1 ≤ N a}
    G ^ 2 ≤ (∫ a, gap (N a - 1) * H a ^ (1 / 4 : ℝ) * ρ a ∂μ) →
    R ^ 2 ≤ (∫ a, delayedLevelError A ramp h δ (N a) a * ρ a ∂μ) →
    Q ^ 2 ≤ (∫ a, low (N a) * H a ^ (6 : ℕ) * ρ a ∂μ) →
    B ^ 2 ≤ levelTestReconstructionConstant k L ^ 2 * ‖hY.toLp Y‖ ^ 2 +
      ∫ a, delayedLevelError A S h δ (N a) a * ρ a ∂μ := by
  intro N H ρ μ hG hR hQ
  let eG := fun a ↦ gap (N a - 1) * H a ^ (1 / 4 : ℝ) * ρ a
  let eR := fun a ↦ delayedLevelError A ramp h δ (N a) a * ρ a
  let eQ := fun a ↦ low (N a) * H a ^ (6 : ℕ) * ρ a
  let e := fun a ↦ delayedLevelError A S h δ (N a) a * ρ a
  have he : Integrable e μ := graphJoin_delayedLevelError_integrableOn hs hX hY hbudget j
  by_cases hk₀ : k = 0
  · have hz : B = 0 := le_antisymm (by simpa only [hk₀, zero_mul] using hcoercive) hB
    rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    refine add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (integral_nonneg_of_ae ?_)
    have hm : MeasurableSet {a | max j 1 ≤ N a} :=
      measurableSet_le measurable_const (monotone_delayedLevelCount hs).measurable
    filter_upwards [ae_restrict_mem (μ := ν[a₀]) hm] with a ha
    have hn : 0 < N a := Nat.zero_lt_one.trans_le ((le_max_right j 1).trans ha)
    exact mul_nonneg (hbudget a hn).1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hkpos := lt_of_le_of_ne hk (Ne.symm hk₀)
  have hNm : Measurable N := (monotone_delayedLevelCount hs).measurable
  have haSet : MeasurableSet {a | max j 1 ≤ N a} :=
    measurableSet_le measurable_const hNm
  have hH : Measurable H :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  have hL' : Measurable (levelDelayLog h δ) := Real.measurable_log.comp hH.inv
  have hρ : Integrable ρ μ := (graphJoin_integrable_slice_density hX hY).restrict
  have hstageMeas (f : ℕ → ℝ) : Measurable (fun a ↦ f (N a - 1)) :=
    (measurable_of_countable (fun n : ℕ ↦ f (n - 1))).comp hNm
  have hrate : Measurable (fun a ↦ if a ≤ A (N a - 1) then
      Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A (N a - 1))) ^ 2 else 0) :=
    ((Real.continuous_sqrt.measurable.comp hL').div
      ((Real.continuous_sqrt.measurable.comp (hstageMeas A)).pow_const (2 : ℕ))).ite
        (measurableSet_le measurable_id (hstageMeas A)) measurable_const
  have heG : AEStronglyMeasurable eG μ :=
    ((hstageMeas gap).mul (hH.pow_const _)).aestronglyMeasurable.mul hρ.aestronglyMeasurable
  have heR : AEStronglyMeasurable eR μ := by
    simp_rw [eR, delayedLevelError_eq_mul]
    exact ((hstageMeas ramp).mul ((hH.pow_const _).add hrate)).aestronglyMeasurable.mul
      hρ.aestronglyMeasurable
  have heQ : AEStronglyMeasurable eQ μ :=
    (((measurable_of_countable low).comp hNm).mul (hH.pow_const _)).aestronglyMeasurable.mul
      hρ.aestronglyMeasurable
  have hnonneg (a : ℝ) : 0 ≤ eG a ∧ 0 ≤ eR a ∧ 0 ≤ eQ a := by
    have hp : 0 ≤ H a := (mul_pos hh (Real.exp_pos _)).le
    have hrho : 0 ≤ ρ a := add_nonneg (sq_nonneg _) (sq_nonneg _)
    refine ⟨mul_nonneg (mul_nonneg (hgap _) (Real.rpow_nonneg hp _)) hrho, ?_,
      mul_nonneg (mul_nonneg (hlow _) (pow_nonneg hp _)) hrho⟩
    unfold eR
    rw [delayedLevelError_eq_mul]
    apply mul_nonneg (mul_nonneg (hramp _) _) hrho
    split_ifs
    · exact add_nonneg (Real.rpow_nonneg hp _) (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
    · exact add_nonneg (Real.rpow_nonneg hp _) le_rfl
  have hbound : ∀ᵐ a ∂μ, 6 * k ^ 2 * (eG a + eR a + eQ a) ≤ e a := by
    have htime : ∀ᵐ a ∂μ, a ∈ Ioi a₀ :=
      ae_mono Measure.restrict_le_self (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [htime, ae_restrict_mem (μ := ν[a₀]) haSet] with a ha hj
    have hn : 0 < N a := Nat.zero_lt_one.trans_le ((le_max_right j 1).trans hj)
    have hns : N a - 1 + 1 = N a := Nat.sub_add_cancel hn
    have hj' : j ≤ N a - 1 + 1 := hns.symm ▸ (show j ≤ N a from (le_max_left j 1).trans hj)
    have hb := hstage (N a - 1) hj'
    rw [hns] at hb
    have hHp : 0 < H a := mul_pos hh (Real.exp_pos _)
    have hH₁ : H a ≤ 1 := (mul_le_of_le_one_right hh.le
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (ha₀.trans ha.le)))).trans hh₁
    exact graphJoin_level_error_density_le_with_ramp_budget hHp hH₁ (hlow _) (hgap _)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)) hb
  have hk6 : 0 < 6 * k ^ 2 := by positivity
  have hsum : ∀ᵐ a ∂μ, eG a + eR a + eQ a ≤ (6 * k ^ 2)⁻¹ * e a :=
    hbound.mono fun a ha ↦ by
      rw [← div_eq_inv_mul, le_div_iff₀ hk6, mul_comm]
      exact ha
  have hdom := he.const_mul (6 * k ^ 2)⁻¹
  have hgi := hdom.mono_nonneg heG (ae_of_all _ fun a ↦ (hnonneg a).1)
    (hsum.mono fun a ha ↦ le_trans (by linarith only [(hnonneg a).2.1, (hnonneg a).2.2]) ha)
  have hri := hdom.mono_nonneg heR (ae_of_all _ fun a ↦ (hnonneg a).2.1)
    (hsum.mono fun a ha ↦ le_trans (by linarith only [(hnonneg a).1, (hnonneg a).2.2]) ha)
  have hqi := hdom.mono_nonneg heQ (ae_of_all _ fun a ↦ (hnonneg a).2.2)
    (hsum.mono fun a ha ↦ le_trans (by linarith only [(hnonneg a).1, (hnonneg a).2.1]) ha)
  rw [Lp.norm_toLp, toReal_eLpNorm]
  exact graphJoin_level_sq_le_of_component_integrals hB hk hL hcoercive hforce
    hgi hri hqi he hG hR hQ hbound

/-- The actual uncut level pair and adjoint coordinates give the three
weighted slice inputs used by the physical ramp and low-output bounds. -/
theorem graphJoin_annular_slices_of_level_coordinates
    {A t K : ℕ → ℝ} {h δ γ Cb r a₀ : ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ha₀ : 0 ≤ a₀)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℕ → ℝ) (w : ST → ℝ) (U : ST → ℂ) :
    let H := sourceScheduleScale h δ
    let q := physicalLevelTestPairs H A (levelPhysicalCutoffKernels r H g lo hi) w
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K γ h δ Cb⁻¹ (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (weightedLevelFrequencyWeight hs t K γ h δ Cb z)⁻¹ • U z
    MemLp X 2 (sourceTailMeasure a₀) → MemLp Y 2 (sourceTailMeasure a₀) →
    ∀ᵐ a ∂ν[a₀],
      let I := Finset.Icc 1 (delayedLevelCount A hs a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
      let V := fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      MemLp (fun ξ ↦ annularTailPlus I K' Δ (γ * a) Cb (H a) ξ •
        (japaneseBracket ξ • W ξ)) 2 volume ∧
      MemLp (fun ξ ↦ annularTailVelocity I K' Δ (γ * a) Cb (H a) ξ • V ξ) 2 volume ∧
      MemLp (fun ξ ↦ annularTailMinus I K' Δ (γ * a) Cb (H a) ξ • U (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ X (a, ξ)) 2 volume = annularTailX I K' Δ (γ * a) Cb (H a) W V ∧
      lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume = annularTailY I K' Δ (γ * a) Cb (H a)
        (fun ξ ↦ U (a, ξ)) := by
  intro H q X Y hX hY
  have slices {V' : Type} [NormedAddCommGroup V'] {F : ST → V'}
      (hF : MemLp F 2 (sourceTailMeasure a₀)) :
      ∀ᵐ a ∂ν[a₀], MemLp (fun ξ ↦ F (a, ξ)) 2 volume := by
    change MemLp F 2 ((ν[a₀]).prod volume) at hF
    filter_upwards [hF.aestronglyMeasurable.prodMk_left,
      (hF.integrable_norm_pow two_ne_zero).prod_right_ae] with a hm hi
    exact (memLp_two_iff_integrable_sq_norm hm).2 hi
  filter_upwards [slices hX, slices hY,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi a₀) measurableSet_Ioi]
    with a hXa hYa ha
  dsimp only
  have ha' : 0 ≤ a := ha₀.trans ha.le
  have hL : 0 ≤ levelDelayLog h δ a := by
    rw [levelDelayLog_eq hh]
    exact add_nonneg (mul_nonneg hδ ha') (Real.log_nonneg ((one_le_inv₀ hh).2 hh₁))
  have hpair := physicalLevelTestPairs_zero_eq_identity H A
    (levelPhysicalCutoffKernels r H g lo hi) w a
  have hXeq (ξ : Space) :
      X (a, ξ) = WithLp.toLp 2
        (annularTailPlus (Finset.Icc 1 (delayedLevelCount A hs a)) (fun l ↦ K (l - 1))
          (fun l ↦ smoothStageIncrement A t δ (l - 1) a) (γ * a) Cb (H a) ξ •
          (japaneseBracket ξ • weightedLevelTestFourier w (a, ξ)),
         annularTailVelocity (Finset.Icc 1 (delayedLevelCount A hs a)) (fun l ↦ K (l - 1))
          (fun l ↦ smoothStageIncrement A t δ (l - 1) a) (γ * a) Cb (H a) ξ •
          weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)) := by
    dsimp only [X]
    rw [show q 0 a = _ from hpair]
    simp_rw [weightedLevelFrequencyWeight_eq_stage ht hgap hs]
    unfold levelWeightedOutput levelIdentityPair annularTailVelocity annularTailPlus thresholdWeightPlus
    dsimp only
    have hW : 0 < thresholdWeight (Finset.Icc 1 (delayedLevelCount A hs a))
        (fun l ↦ K (l - 1)) (fun l ↦ smoothStageIncrement A t δ (l - 1) a)
        (γ * a) Cb⁻¹ (H a) (japaneseBracket ξ) := Real.exp_pos _
    rw [Real.exp_neg, Real.exp_log hW,
      show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by ring, Real.rpow_neg hL, ← WithLp.toLp_smul, Prod.smul_mk]
    simp only [mul_smul, levelDelayLog, H]
  have hYa' : MemLp (fun ξ ↦ annularTailMinus (Finset.Icc 1 (delayedLevelCount A hs a))
      (fun l ↦ K (l - 1)) (fun l ↦ smoothStageIncrement A t δ (l - 1) a)
      (γ * a) Cb (H a) ξ • U (a, ξ)) 2 volume := by
    unfold annularTailMinus thresholdWeightMinus
    simpa only [Y, weightedLevelFrequencyWeight_eq_stage ht hgap hs] using hYa
  have hw := memLp_level_fst hXa
  have hv := memLp_level_snd hXa
  simp only [hXeq, WithLp.toLp_fst, WithLp.toLp_snd] at hw hv
  exact ⟨hw, hv, hYa',
    (physical_level_midpoint_scheduled_norms (r := r) ht hgap hs hL g lo hi w
      (fun ξ ↦ U (a, ξ)) hw hv).1,
    (physical_level_midpoint_scheduled_norms (r := r) ht hgap hs hL g lo hi w
      (fun ξ ↦ U (a, ξ)) hw hv).2⟩

/-- Use separate derivative constants on the successive ramps and sum the
disjoint neighboring contributions at the common kernel radius. -/
theorem exists_graphJoin_stagewise_ramp_budget
    {S : Set Space} (hS : IsCompact S)
    {K width Djet : ℕ → ℝ} {c Cb M δ D Dβ r radius outerRadius : ℝ}
    (hc : 0 < c) (hK : ∀ i, 1 ≤ K i) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 1 ≤ K i / (2 * Cb)) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hDjet : ∀ i, 1 ≤ Djet i) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (hDβ : 0 ≤ Dβ) (hr : 0 < r) (hmargin : radius + r < outerRadius) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧
    ∀ {budget : ℕ → ℝ}, (∀ i, C i ≤ budget i) →
    ∀ {A t : ℕ → ℝ}, (∀ l, 1 ≤ A l) → (∀ l, 0 < t l) →
      (∀ l, A l + t l + 10 ≤ A (l + 1) - Real.sqrt (A (l + 1))) →
      ∀ (hstart : Tendsto (fun l ↦ A l - Real.sqrt (A l)) atTop atTop),
      ∀ {h γ a₀ b : ℝ} {T : Set ℝ} {x₀ : Space},
      0 < h → h ≤ Real.exp (-1) → 0 ≤ a₀ → IsCompact T →
      ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ} {U : ST → ℂ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, g k l z * ξ k * ξ l) →
      (∀ a x y, x ∉ S → y ∉ S → ∀ k l, g k l (a, x) = g k l (a, y)) →
      (∀ k, ContDiff ℝ ∞ (B k)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius →
      let H := sourceScheduleScale h δ
      let R := fun i ↦ Real.sqrt (A i)
      let N := delayedLevelCount A hstart
      let E := fun i ↦ Icc (A i - R i) (A i)
      let J := fun a ↦ Finset.Icc 1 (N a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun a l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun a ξ ↦ weightedLevelTestFourier w (a, ξ)
      let Wt := fun a ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      let X := fun a ↦ annularTailX (J a) K' (Δ a) (γ * a) Cb (H a) (W a) (Wt a)
      let Y := fun a ↦ annularTailY (J a) K' (Δ a) (γ * a) Cb (H a) (fun ξ ↦ U (a, ξ))
      let μ := (volume : Measure ℝ).restrict (Ioi a₀)
      let ρ := fun a ↦ X a ^ 2 + Y a ^ 2
      let error := fun a ↦ delayedLevelError A budget h δ (N a) a * ρ a
      let lo := levelTransitionLo K width
      let hi := levelTransitionHi K width
      let kernels := levelPhysicalCutoffKernels r H g lo hi
      let ramp := fun i ↦ physicalLevelKernelRampCommutator (A i) (R i) B g V b (kernels i) w
      (∀ i, ∀ a ∈ E i, a₀ < a →
        |deriv H a / H a| ≤ D ∧ (∀ k l x, |g k l (a, x)| ≤ D) ∧
        (∀ k l x, |deriv (fun s ↦ g k l (s, x)) a| ≤ D) ∧
        (∀ m : Fin 3, ∀ k l x,
          |deriv (fun s : ℝ ↦ g k l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ k x, |B k (a, x)| ≤ Dβ) ∧
        (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ)) →
      (∀ i, ∀ a ∈ E i, a₀ < a →
        let metric := levelScheduleMetric g
        let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun s ↦ metric s x) a
        (∀ x, ContDiff ℝ 2 (fun s ↦ metric s x)) ∧
        (∀ x ξ, levelMetricSq (metric a x) ξ ≤ M ^ 2 * ‖ξ‖ ^ 2) ∧
        ContDiff ℝ ∞ jet ∧
        (∀ k ≤ 2 * (i + 1 + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet i ^ k * Djet i / Real.sqrt (H a) ^ k)) →
      (∀ i, ∀ᵐ a ∂μ, a ∈ E i →
        MemLp (fun ξ ↦ annularTailPlus (J a) K' (Δ a) (γ * a) Cb (H a) ξ •
          (japaneseBracket ξ • W a ξ)) 2 volume ∧
        MemLp (fun ξ ↦ annularTailVelocity (J a) K' (Δ a) (γ * a) Cb (H a) ξ • Wt a ξ) 2 volume ∧
        MemLp (fun ξ ↦ annularTailMinus (J a) K' (Δ a) (γ * a) Cb (H a) ξ • U (a, ξ)) 2 volume) →
      MemLp X 2 μ → MemLp Y 2 μ →
      (∀ i, tsupport (ramp i) ⊆ T ×ˢ Metric.ball x₀ outerRadius) ∧
      ∀ j : ℕ,
        let active := {a | max j 1 ≤ N a}
        let rampPart := (if j = 0 then 0 else ramp (j - 1)) - ramp j
        let G := fun z : ST ↦ Real.exp (-smoothLevel γ (δ / 32) A t j z.1) •
          (rampPart z : ℂ)
        IntegrableOn error active μ →
          MemLp G 2 (sourceTailMeasure a₀) ∧
          lpNorm G 2 (sourceTailMeasure a₀) ^ 2 ≤ ∫ a in active, error a ∂μ := by
  choose C hC hestimate using fun i ↦ exists_weighted_level_physical_ramp_bound i hS
    hc (hK i) (hwid i) (hsep i) hM hcM hCb (hDjet i) hδ hD hDβ hr hmargin
  refine ⟨C, hC, ?_⟩
  intro budget hbudget A t hA ht hgap hstart h γ a₀ b T x₀ hh hh₁ ha₀ hT
    g B V w U hg hell hext hB hV hw hwc hws H R N E J K' Δ W Wt X Y μ ρ error lo hi
    kernels ramp hcoeff hmetric hweights hX hY
  have hramp (i j : ℕ) (hj : j = i ∨ j = i + 1) :=
    hestimate i hA ht hgap hstart hj hh hh₁ ha₀ hT hg hell hext hB hV hw hwc hws
      (hcoeff i) (hmetric i) (hweights i) hX hY
  refine ⟨fun i ↦ (hramp i i (Or.inl rfl)).1, ?_⟩
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (zero_lt_one.trans_le (hK i))).le.trans
      (levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)).1.le
  have hhi (i : ℕ) : lo i < hi i := by
    obtain ⟨_, h₁, h₂, _⟩ := levelTransition_bounds (zero_lt_one.trans_le (hK i)) (hwid i)
    exact h₁.trans h₂
  have hScale : ∀ᵐ a ∂μ, H a ≤ 1 := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioi a₀) measurableSet_Ioi]
      with a ha
    have ha' : 0 ≤ a := ha₀.trans (show a₀ < a from ha).le
    exact (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha'))).trans
      (hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num)))
  have hbudget₀ (i : ℕ) : 0 ≤ budget i := (hC i).trans (hbudget i)
  have herr₀ (a : ℝ) : 0 ≤ error a := by
    have h₁ := mul_nonneg (hbudget₀ (N a - 1))
      (Real.rpow_nonneg (hHp a).le (1 / 4 : ℝ))
    have h₂ := div_nonneg (mul_nonneg (hbudget₀ (N a - 1))
      (Real.sqrt_nonneg (levelDelayLog h δ a))) (sq_nonneg (Real.sqrt (A (N a - 1))))
    unfold error delayedLevelError
    split_ifs
    · exact mul_nonneg (add_nonneg h₁ h₂) (by positivity : 0 ≤ X a ^ 2 + Y a ^ 2)
    · exact mul_nonneg (add_nonneg h₁ le_rfl) (by positivity : 0 ≤ X a ^ 2 + Y a ^ 2)
  intro j active rampPart G herror
  let F := smoothLevel γ (δ / 32) A t j
  let weighted := fun i (z : ST) ↦ Real.exp (-F z.1) • (ramp i z : ℂ)
  let ν := sourceTailMeasure a₀
  have hindicator (i : ℕ) : Integrable ((E i).indicator error) (μ.restrict active) :=
    Integrable.indicator herror measurableSet_Icc
  have hbound (i : ℕ) (hj : j = i ∨ j = i + 1) :
      MemLp (weighted i) 2 ν ∧ lpNorm (weighted i) 2 ν ^ 2 ≤
        ∫ a in active, (E i).indicator error a ∂μ := by
    obtain ⟨_, hm, hn⟩ := hramp i j hj
    refine ⟨hm, ?_⟩
    rw [integral_indicator measurableSet_Icc] at hn
    refine hn.trans ?_
    have hρ (a : ℝ) : 0 ≤ (E i).indicator ρ a := by
      by_cases ha : a ∈ E i
      · rw [indicator_of_mem ha]
        exact add_nonneg (sq_nonneg _) (sq_nonneg _)
      · rw [indicator_of_notMem ha]
    have hmul (a : ℝ) : (E i).indicator error a =
        delayedLevelError A budget h δ (N a) a * (E i).indicator ρ a :=
      indicator_mul_right _ _ _
    have hcut_integrable : IntegrableOn
        (fun a ↦ delayedLevelError A budget h δ (N a) a * (E i).indicator ρ a) active μ :=
      (hindicator i).congr (Eventually.of_forall hmul)
    have hb := level_test_ramp_integral_le_of_budget (μ := μ) (ρ := (E i).indicator ρ)
      hh (hC i) (hbudget i) (zero_lt_one.trans_le (hA i)) ht hgap hstart hj hbudget₀ hScale
      (Eventually.of_forall hρ) hcut_integrable
    refine le_trans ?_ (hb.trans_eq (integral_congr_ae
      (Eventually.of_forall fun a ↦ (hmul a).symm)))
    apply le_of_eq
    apply setIntegral_congr_fun measurableSet_Icc
    intro a ha
    change C i * (H a ^ 6 + (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i) * ρ a =
      C i * (H a ^ 6 + (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i) * (E i).indicator ρ a
    rw [indicator_of_mem (show a ∈ E i from ha)]
  obtain ⟨hright, hrightN⟩ := hbound j (Or.inl rfl)
  by_cases hj : j = 0
  · have heq : G = -weighted j := by
      funext z
      simp only [G, rampPart, hj, ite_true, zero_sub, Pi.neg_apply, Complex.ofReal_neg,
        smul_neg, weighted, F]
    rw [heq, lpNorm_neg]
    refine ⟨hright.neg, hrightN.trans ?_⟩
    apply integral_mono (hindicator j) herror
    intro a
    by_cases ha : a ∈ E j
    · rw [indicator_of_mem ha]
    · rw [indicator_of_notMem ha]
      exact herr₀ a
  · have hjs : j - 1 + 1 = j := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj)
    obtain ⟨hleft, hleftN⟩ := hbound (j - 1) (Or.inr hjs.symm)
    have heq : G = weighted (j - 1) - weighted j := by
      funext z
      simp only [G, rampPart, hj, ite_false, Pi.sub_apply, Complex.ofReal_sub,
        smul_sub, weighted, F]
    have hdisj : Disjoint (E (j - 1)) (E j) := by
      have hsep' := hgap (j - 1)
      rw [hjs] at hsep'
      have hlt : A (j - 1) < A j - R j := by
        dsimp only [R]
        linarith only [hsep', ht (j - 1)]
      exact Set.disjoint_left.mpr fun _ ha hb ↦ (hlt.trans_le hb.1).not_ge ha.2
    have hz (i : ℕ) (z : ST) (hz' : z.1 ∉ E i) : weighted i z = 0 := by
      have hz'' : z.1 ≤ A i - R i ∨ A i ≤ z.1 := by
        rcases not_and_or.mp hz' with hl | hh
        · exact Or.inl (lt_of_not_ge hl).le
        · exact Or.inr (lt_of_not_ge hh).le
      have hzero := physicalLevelRampCommutator_eq_zero_of_outside (r := r) (b := b)
        (V := V) hHs hHp hg hc hell (hlo i) (hhi i) hB hw hwc
        (Real.sqrt_pos.2 (zero_lt_one.trans_le (hA i))) hz'' z.2
      change Real.exp (-F z.1) • (ramp i z : ℂ) = 0
      have hzero' : ramp i z = 0 := hzero
      rw [hzero', Complex.ofReal_zero, smul_zero]
    have hzero (z : ST) : weighted (j - 1) z = 0 ∨ weighted j z = 0 := by
      by_cases ha : z.1 ∈ E (j - 1)
      · exact Or.inr (hz j z (fun hb ↦ Set.disjoint_left.mp hdisj ha hb))
      · exact Or.inl (hz (j - 1) z ha)
    rw [heq, lpNorm_two_sub_sq_of_pointwise_disjoint hleft hright hzero]
    refine ⟨hleft.sub hright, (add_le_add hleftN hrightN).trans ?_⟩
    rw [← integral_add (hindicator (j - 1)) (hindicator j)]
    apply integral_mono ((hindicator (j - 1)).add (hindicator j)) herror
    intro a
    change (E (j - 1)).indicator error a + (E j).indicator error a ≤ error a
    by_cases ha : a ∈ E (j - 1)
    · rw [indicator_of_mem ha, indicator_of_notMem (fun hb ↦ Set.disjoint_left.mp hdisj ha hb),
        add_zero]
    · rw [indicator_of_notMem ha, zero_add]
      by_cases hb : a ∈ E j
      · rw [indicator_of_mem hb]
      · rw [indicator_of_notMem hb]
        exact herr₀ a

/-- Construct the contracted inverse for the actual level pairs on a common
schedule with cycle-frequency centers and widths. The constants for the
source and stage-zero reconstruction precede the spatial jet bounds. The
cutoff errors are fixed before the start times. The annular commutator is
supplied in its physical squared norm on the same active set and with the
same weight. -/
theorem AdjointProfiles.exists_graphJoin_level_pair_inverse
    {P δ Ωε J b Cbasic Cb c M D Dβ r R outer : ℝ} (F : AdjointProfiles 3 P)
    {Ω : Fin 2 → ℝ} {U : Set (Fin 3 → ℝ)} {Ssp : Set Space} {x₀ xExterior : Space}
    {K width : ℕ → ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω Ωε J) (hbasic : 0 ≤ Cbasic)
    (hSsp : IsCompact Ssp)
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hCb : 100 * M ≤ Cb) (hr : 0 < r) (hmargin : R + r < outer)
    (hball : ∀ x : ScalarCoordinates 3,
      (levelPhysicalCoordinates x).2 ∈ Metric.ball x₀ outer → x.2 ∈ U)
    (hK : ∀ i, 1 ≤ K i) (hKm : Monotone K) (hwid : ∀ i, 0 < width i)
    (hsep : ∀ i, 2 < K i / Cb) (hδD : δ ≤ D) (hDβ : 0 ≤ Dβ) :
    ∃ Dzero ≥ (1 : ℝ),
      ∀ (Djet η Clarge GapCost : ℕ → ℝ), (∀ i, 1 ≤ Djet i) → (∀ i, 0 < η i) →
        (∀ i, 0 < Clarge i) → (∀ i, 0 ≤ GapCost i) →
        (∀ i, ∀ h > 0, ∀ θ s,
          s ∈ Icc (b + 100 * δ) (b + 100 * δ + (i + 1 : ℕ) * (δ / 32)) →
          ∀ u : ScalarCoordinates 3 → ℂ,
          IsAdjointTest U u → (∀ x ∈ tsupport u, carrierScale h δ x.1 < η i) →
          adjointLargeNorm (carrierScale h δ) u ≤
            Clarge i * (scalarL2Norm (F.operator δ Ω Ωε h θ s u) +
              adjointLowNorm (carrierScale h δ) u)) →
      ∃ (Drec budget shift τ : ℕ → ℝ),
        (∀ i, 1 ≤ Drec i) ∧ Drec 0 ≤ Dzero ∧ (∀ i, 1 ≤ budget i) ∧
        (∀ i, 0 < shift i) ∧ (∀ i, 0 < τ i) ∧
      ∀ {h a₀ : ℝ} {A t : ℕ → ℝ} (θ : Fin 2 → AddCircle P)
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      0 < h → h ≤ Real.exp (-1) → 0 ≤ a₀ →
      (∀ i, 4 < A i) → (∀ i, 0 < t i) →
      (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      (4 * Dzero) ^ 4 ≤ Real.log (1 / h) →
      (∀ i, max (max (K i ^ 16) ((levelReconstructionSum Drec (i + 1)) ^ 2))
        (max (Real.log (1 / shift i)) (4 * Real.log (10 ^ 6 * budget i))) <
          levelDelayLog h δ (A i / 2)) →
      (∀ i, budget i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) →
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i) →
      let H := sourceScheduleScale h δ
      let N := delayedLevelCount A hs
      let B := fun i ↦ F.B δ Ω Ωε h θ i ∘ levelPhysicalCoordinates.symm
      let g := fun i l ↦ F.b δ Ω Ωε h θ i l ∘ levelPhysicalCoordinates.symm
      let V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)
      (∀ u : ScalarCoordinates 3 → ℂ, IsAdjointTest U u →
        adjointBracketNorm u + adjointTruncatedTimeNorm (carrierScale h δ) u ≤
          Cbasic * scalarL2Norm (F.operator δ Ω Ωε h θ (b + 100 * δ) u)) →
      ∀ _hV : ContDiff ℝ ∞ V,
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ l, g i l z * ξ i * ξ l) →
      (∀ (z : ST) (ξ : Space), ∑ i, ∑ l, g i l z * ξ i * ξ l ≤ M ^ 2 * ‖ξ‖ ^ 2) →
      (∀ a x, x ∉ Ssp → ∀ i l, g i l (a, x) = g i l (a, xExterior)) →
      (∀ x, ContDiff ℝ 2 (fun a ↦ levelScheduleMetric g a x)) →
      (∀ a i l x, |g i l (a, x)| ≤ D) →
      (∀ a i l x, |deriv (fun s ↦ g i l (s, x)) a| ≤ D) →
      (∀ a > a₀,
        (∀ m : Fin 3, ∀ i l x,
          |deriv (fun s : ℝ ↦ g i l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ i x, |B i (a, x)| ≤ Dβ) ∧
        (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ)) →
      (∀ a ≥ 0, let jet := fun x (k : Fin 3) ↦
          iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric g s x) a
        ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 13), ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k) →
      let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
        (levelTransitionHi K width)
      let Popp := physicalLevelOperator B g V b
      let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
      let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
      let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
      (∀ (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
        let q := physicalLevelTestPairs H A kernels w
        let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
          (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
        let Y := fun z ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
        let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
          (Popp (Q i w) z - Q i (Popp w) z)
        let G := (if j = 0 then 0 else gap (j - 1)) - gap j
        lpNorm (weightedLevelTestFourier
          (physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G))
          2 (sourceTailMeasure a₀) ^ 2 ≤
          ∫ a in {a | max j 1 ≤ N a}, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
            (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
              lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀]) →
      ∃ (Bvec : ST → Space) (hBvec : ContDiff ℝ ∞ Bvec)
        (hg : ∀ i l, ContDiff ℝ ∞ (g i l)) (G : E[a₀] →L[ℝ] E[a₀]),
        (∀ z i, Bvec z i = B i z) ∧ ‖G‖ ≤ 1 ∧
        (∀ f : E[a₀], jointConjReflection (ν[a₀]) f = -f → G f = 0) ∧
        (∀ f : E[a₀], G (jointConjReflection (ν[a₀]) f) = jointConjReflection (ν[a₀]) (G f)) ∧
        ∀ (v : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) f,
          let adjoint := weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall x₀ R)
            hBvec (contDiff_backwardHalfDivergenceShift hBvec (-b)) hg
          let lhs := fun z ↦ ((Wminus z)⁻¹ • G f z) * conj (weightedLevelTestFourier (adjoint v) z)
          let rhs := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z) *
            conj (weightedLevelTestFourier (v : ST → ℝ) z)
          Integrable lhs (sourceTailMeasure a₀) ∧ Integrable rhs (sourceTailMeasure a₀) ∧
            (∫ z, (lhs z).re ∂sourceTailMeasure a₀) = ∫ z, (rhs z).re ∂sourceTailMeasure a₀ := by
  have hD : 0 ≤ D := hδ.le.trans hδD
  have hCbp : 0 < Cb := by linarith only [hM, hCb]
  have hKp (i : ℕ) : 0 < K i := zero_lt_one.trans_le (hK i)
  have hsep' (i : ℕ) : 1 ≤ K i / (2 * Cb) := by
    rw [le_div_iff₀ (mul_pos zero_lt_two hCbp), one_mul]
    exact ((lt_div_iff₀ hCbp).mp (hsep i)).le
  obtain ⟨restricted, hrestricted, hSourceBudget⟩ :=
    exists_physical_level_common_schedule_source_bound_before_jets hSsp hr hc hD hM hcM
      (show 6 * M < Cb by linarith only [hM, hCb]) hK hKm hwid
  let L := fun j ↦ restricted j + 1
  have hL (j : ℕ) : 1 ≤ L j := le_add_of_nonneg_left (hrestricted j)
  let Dzero := max 1 (3 * (1 + 100 * δ) * Cbasic * (restricted 0 + 1))
  refine ⟨Dzero, le_max_left _ _, ?_⟩
  intro Djet η Clarge GapCost hDjet hη hlarge hGapCost frozen
  obtain ⟨τ, hτ, hcoercive⟩ := F.exists_level_test_pair_coercivity_of_start_gap
    hδ hF hbasic hlarge frozen
  obtain ⟨Bad, hBad, hEncoding⟩ := exists_graphJoin_scheduled_midpoint_encoding
    hSsp hc hM hcM hCb hδ.le hr hK hKm hwid hDjet
  obtain ⟨ηsrc, hηsrc, hsource⟩ := hSourceBudget Djet hDjet
  obtain ⟨Low, hLow, hlow⟩ := exists_physical_level_transition_adjointLowNorm_sq_le
    (C := Cb) hSsp hc hM hcM hCb hr hδ.le hK hwid hsep hDjet
  obtain ⟨Ramp, hRamp, hramp⟩ := exists_graphJoin_stagewise_ramp_budget
    hSsp hc hK hwid hsep' hM hcM hCb (fun i ↦ hDjet (i + 1)) hδ.le hD hDβ hr hmargin
  let k := levelTestCoercivityConstant Cbasic Clarge (100 * δ) δ
  have hk (j : ℕ) : 0 ≤ k j := by
    unfold k levelTestCoercivityConstant
    apply mul_nonneg (by positivity)
    split_ifs
    · exact hbasic
    · exact mul_nonneg (by norm_num) (hlarge _).le
  let Drec := fun j ↦ levelTestReconstructionConstant (k j) (L j)
  have hDrec (j : ℕ) : 1 ≤ Drec j := one_le_graphJoin_level_reconstruction_constant _ _
  have hDzero : Drec 0 ≤ Dzero :=
    graphJoin_levelTestReconstructionConstant_zero_le hδ.le hbasic le_rfl
      (zero_le_one.trans (hL 0)) le_rfl
  let shift := fun i ↦ min (η i) (ηsrc (i + 1))
  have hshift (i : ℕ) : 0 < shift i := lt_min (hη i) (hηsrc (i + 1)).1
  obtain ⟨S, hS, hReconstruction, hStage⟩ := exists_graphJoin_level_error_budget (k := k)
    (C := Bad) (fun n ↦ zero_le_one.trans (hLow n)) hRamp hGapCost
  let budget := fun i ↦ S i + Ramp i
  have hSB (i : ℕ) : S i ≤ budget i := le_add_of_nonneg_right (hRamp i)
  have hRB (i : ℕ) : Ramp i ≤ budget i := le_add_of_nonneg_left (zero_le_one.trans (hS i))
  refine ⟨Drec, budget, shift, τ, hDrec, hDzero, (fun i ↦ (hS i).trans (hSB i)), hshift,
    hτ, ?_⟩
  intro h a₀ A t θ hs hh hhsmall ha₀ hA ht hhalf hgap hlogZero hlog hcost hcurv H N B g V
    basic hV hell hupp hext htime hg₀ hg₁ hcoeff hjet kernels Popp Q Wplus Wminus hPhysicalGap
  have hzero := graphJoin_levelReconstructionSum_zero_sq_le_log (δ := δ) hh
    (zero_le_one.trans (hDrec 0)) hDzero hlogZero
  have hh₁ : h < 1 := hhsmall.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  have hA₁ (i : ℕ) : 1 ≤ A i := (by norm_num : (1 : ℝ) ≤ 4).trans (hA i).le
  have hbs (i : Fin 3) : ContDiff ℝ ∞ (B i) :=
    (hF.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff
  have hg (i l : Fin 3) : ContDiff ℝ ∞ (g i l) :=
    (hF.smooth_metric h hh θ i l).comp levelPhysicalCoordinates.symm.contDiff
  let Bvec := fun z : ST ↦ WithLp.toLp 2 (fun i ↦ B i z)
  have hBvec : ContDiff ℝ ∞ Bvec :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.mpr hbs)
  let hcs := contDiff_backwardHalfDivergenceShift hBvec (-b)
  have hscale (i : ℕ) (a : ℝ) (ha : A i - Real.sqrt (A i) ≤ a) :
      H a < η i ∧ H a < ηsrc (i + 1) :=
    graphJoin_scale_pair_lt_of_half_log hh hδ (hη i) (hηsrc (i + 1)).1 (hA i)
      (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hlog i)) ha
  have hjetSmall (a : ℝ) (ha : 0 ≤ a) :
      let jet := fun x (k : Fin 3) ↦ iteratedDeriv (k : ℕ) (fun s ↦ levelScheduleMetric g s x) a
      ContDiff ℝ ∞ jet ∧ ∀ k ≤ 2 * (N a + 11), ∀ x,
        ‖iteratedFDeriv ℝ k jet x‖ ≤ Djet (N a) ^ k * Djet (N a) / Real.sqrt (H a) ^ k :=
    ⟨(hjet a ha).1, fun m hm ↦ (hjet a ha).2 m (by omega)⟩
  have hBbudget (i : ℕ) : 1 ≤ budget i := (hS i).trans (hSB i)
  have hbudget (a : ℝ) (ha : 0 < N a) :=
    (graphJoin_level_budget_at_active_stage hs hh hδ ht (hDrec 0)
      (fun i ↦ (hKp i).le) hBbudget hshift hA hhalf hgap hlog hcost ha).2.2
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  let adjoint := weightedLevelWaveAdjoint (V := V) (Ioi a₀ ×ˢ Metric.closedBall x₀ R) hBvec hcs hg
  have hAdj (w : weightedLevelCompactTests (Ioi a₀ ×ˢ Metric.closedBall x₀ R)) :
      adjoint w = Popp w :=
    weightedLevelWaveAdjoint_eq_physicalLevelOperator hBvec hg b w
  obtain ⟨G, hG, hZero, _, hRefl, _, hPair⟩ :=
    exists_weighted_level_wave_inverse hs ha₀ hh hh₁ hδ ht hDrec (fun i ↦ (hKp i).le) hBbudget
      hshift (fun i ↦ (hReconstruction i).trans (hSB i)) hA hhalf hgap hzero hlog hcost
      (Metric.closedBall x₀ R) hBvec hcs hg hV (by
    intro w Uw
    have hUw : Uw = weightedLevelTestFourier (Popp w) :=
      congrArg weightedLevelTestFourier (hAdj w)
    let q := physicalLevelTestPairs H A kernels w
    let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
      (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
    let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
    obtain ⟨Tmax, hTmax, hfst, hqZero, hUZero, hInactive, hq, hX, hPairs, hBadOut⟩ :=
      hEncoding ht hA₁ hgap hs (γ := 100 * δ) (b := b) hh hhsmall ha₀ hbs hg hV hext
        htime hell hupp hjetSmall w
    refine ⟨Tmax, q, hTmax, hfst, hqZero, ?_, hInactive, hq, hX,
      (fun j _ ↦ hPairs j), ?_, ?_⟩
    · rw [hUw]
      exact hUZero
    · rw [hUw]
      exact hBadOut
    intro j _
    let T := Prod.fst '' tsupport (w : ST → ℝ)
    have hT : IsCompact T := w.property.2.1.image continuous_fst
    have hTime : T ⊆ Ioi a₀ := fun _ ⟨z, hz, hx⟩ ↦ hx ▸ (w.property.2.2 hz).1
    let wT : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R) :=
      ⟨w, w.property.1, w.property.2.1, fun z hz ↦ ⟨⟨z, hz, rfl⟩, (w.property.2.2 hz).2⟩⟩
    have hws : tsupport (w : ST → ℝ) ⊆ T ×ˢ Metric.closedBall x₀ R := wT.property.2.2
    obtain ⟨_, hY, _, hForce⟩ :=
      hsource ht hA₁ hgap hs (γ := 100 * δ) (b := b) hh hhsmall hδ.le
        (by rwa [abs_of_pos hδ]) ha₀ hbs hg hV hell hupp hg₀ hg₁ hext htime
        (fun i a ha ↦ (hscale i a ha).2.le)
        (fun a ha ↦ hjetSmall a (ha₀.trans ha)) w j
    have hSlices := graphJoin_annular_slices_of_level_coordinates hs ht hgap hh hh₁.le hδ.le
      ha₀ g (levelTransitionLo K width) (levelTransitionHi K width) w
      (weightedLevelTestFourier (Popp w)) hX hY
    let annX := fun a ↦ annularTailX (Finset.Icc 1 (N a)) (fun l ↦ K (l - 1))
      (fun l ↦ smoothStageIncrement A t δ (l - 1) a) ((100 * δ) * a) Cb (H a)
      (fun ξ ↦ weightedLevelTestFourier w (a, ξ))
      (fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ))
    let annY := fun a ↦ annularTailY (Finset.Icc 1 (N a)) (fun l ↦ K (l - 1))
      (fun l ↦ smoothStageIncrement A t δ (l - 1) a) ((100 * δ) * a) Cb (H a)
      (fun ξ ↦ weightedLevelTestFourier (Popp w) (a, ξ))
    have hAnnX : annX =ᵐ[ν[a₀]] fun a ↦ lpNorm (fun ξ ↦ X (a, ξ)) 2 volume :=
      hSlices.mono fun a ha ↦ ha.2.2.2.1.symm
    have hAnnY : annY =ᵐ[ν[a₀]] fun a ↦ lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume :=
      hSlices.mono fun a ha ↦ ha.2.2.2.2.symm
    have memSliceNorm {E : Type} [NormedAddCommGroup E] {v : ST → E}
        (hv : MemLp v 2 (sourceTailMeasure a₀)) :
        MemLp (fun a ↦ lpNorm (fun ξ ↦ v (a, ξ)) 2 volume) 2 (ν[a₀]) := by
      have hi := (integrable_lpNorm_two_sq_and_integral_eq hv).1
      have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hi.aestronglyMeasurable
      simp only [Real.sqrt_sq lpNorm_nonneg] at hm
      apply (memLp_two_iff_integrable_sq_norm hm).2
      simpa only [Real.norm_of_nonneg lpNorm_nonneg] using hi
    have hannX : MemLp annX 2 (ν[a₀]) := MemLp.ae_eq hAnnX.symm (memSliceNorm hX)
    have hannY : MemLp annY 2 (ν[a₀]) := MemLp.ae_eq hAnnY.symm (memSliceNorm hY)
    have hco := hcoercive θ hh hr hmargin ha₀ hT hTime hball basic hKp hwid
      (fun i ↦ zero_lt_one.trans_le (hA₁ i)) ht hgap
      (fun i a ha ↦ (hscale i a ha).1) hcurv hc hell hV wT j
    have hcomm := physical_level_commutator_norm_le_ramp_add_gap (A := A) (t := t)
      (δ := δ) (γ := 100 * δ) (b := b) (a₀ := a₀) hr hT hH hHp hg hc hell hKp hwid hbs hV
      w.property.1 w.property.2.1 hws j
    have hUTime (a : ℝ) (ha : a ∉ T) (ξ : Space) :
        weightedLevelTestFourier (Popp w) (a, ξ) = 0 := by
      have hsupp := (physicalLevelOperator_test hbs hg hV b w.property.1).2
      have hz : (fun x : Space ↦ ((Popp w) (a, x) : ℂ)) = 0 := by
        funext x
        apply Complex.ofReal_eq_zero.mpr
        by_contra hn
        exact ha ⟨(a, x), hsupp (subset_tsupport _ hn), rfl⟩
      change (𝓕 (fun x : Space ↦ ((Popp w) (a, x) : ℂ))) ξ = 0
      rw [hz, Real.fourier_eq]
      simp only [Pi.zero_apply, smul_zero, integral_zero]
    have hlo := hlow (γ := 100 * δ) (U := weightedLevelTestFourier (Popp w))
      hh hhsmall ha₀ hA ht hgap hs hT hTime hg hext htime hell hupp
      w.property.1 w.property.2.1 hws j hjetSmall
      (hSlices.mono fun _ ha _ ↦ ⟨ha.1, ha.2.1, ha.2.2.1⟩) hannX hannY hUTime
    let active := {a | max j 1 ≤ N a}
    have hann (a : ℝ) (ha : a₀ < a) :
        0 ≤ a := ha₀.trans ha.le
    have hcoeff' (i : ℕ) (a : ℝ) (_ : a ∈ Icc (A i - Real.sqrt (A i)) (A i))
        (ha : a₀ < a) :
        |deriv H a / H a| ≤ D ∧ (∀ k l x, |g k l (a, x)| ≤ D) ∧
        (∀ k l x, |deriv (fun s ↦ g k l (s, x)) a| ≤ D) ∧
        (∀ m : Fin 3, ∀ k l x,
          |deriv (fun s : ℝ ↦ g k l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ k x, |B k (a, x)| ≤ Dβ) ∧ (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ) := by
      refine ⟨?_, hg₀ a, hg₁ a, hcoeff a ha⟩
      change |deriv (sourceScheduleScale h δ) a / sourceScheduleScale h δ a| ≤ D
      rw [sourceScheduleScale_deriv_div hh, abs_neg, abs_of_pos hδ]
      exact hδD
    have hRampBudget (a : ℝ) (ha : 0 < N a) :
        0 ≤ delayedLevelError A Ramp h δ (N a) a ∧
        delayedLevelError A Ramp h δ (N a) a ≤ 2 * (10 ^ 6 : ℝ)⁻¹ := by
      rw [delayedLevelError_eq_mul]
      have hn : 0 ≤ H a ^ (1 / 4 : ℝ) +
          (if a ≤ A (N a - 1) then Real.sqrt (levelDelayLog h δ a) /
            (Real.sqrt (A (N a - 1))) ^ 2 else 0) := by
        split_ifs
        · exact add_nonneg (Real.rpow_nonneg (hHp a).le _)
            (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
        · exact add_nonneg (Real.rpow_nonneg (hHp a).le _) le_rfl
      refine ⟨mul_nonneg (hRamp _) hn, ?_⟩
      have hu := (hbudget a ha).2
      rw [delayedLevelError_eq_mul] at hu
      exact (mul_le_mul_of_nonneg_right (hRB _) hn).trans hu
    have hRampInt := graphJoin_delayedLevelError_integrableOn hs hX hY hRampBudget j
    have hAeX := ae_mono (Measure.restrict_le_self (s := active) (μ := ν[a₀])) hAnnX
    have hAeY := ae_mono (Measure.restrict_le_self (s := active) (μ := ν[a₀])) hAnnY
    have hRampInt' : IntegrableOn (fun a ↦ delayedLevelError A Ramp h δ (N a) a *
        (annX a ^ 2 + annY a ^ 2)) active (ν[a₀]) := by
      refine hRampInt.congr ?_
      filter_upwards [hAeX, hAeY] with a hx hy
      rw [hx, hy]
    have hramps := hramp (budget := Ramp) (fun _ ↦ le_rfl) hA₁ ht hgap hs
      (γ := 100 * δ) (b := b) (U := weightedLevelTestFourier (Popp w)) hh hhsmall ha₀ hT hg hell
      (fun a x y hx hy i l ↦ (hext a x hx i l).trans (hext a y hy i l).symm)
      hbs hV w.property.1 w.property.2.1 hws hcoeff'
      (fun i a ha hLate ↦ by
        have hN : N a = i + 1 := (level_ramp_stage_weights ht hgap hs ha.1 ha.2 (100 * δ) δ).1
        obtain ⟨hm, hb⟩ := hjet a (hann a hLate)
        rw [hN] at hb
        exact ⟨htime, fun x ξ ↦ (levelScheduleMetric_sq g a x ξ).symm ▸ hupp (a, x) ξ, hm, hb⟩)
      (fun _ ↦ hSlices.mono fun _ ha _ ↦ ⟨ha.1, ha.2.1, ha.2.2.1⟩) hannX hannY
    have hRampNorm := ((hramps.2 j) hRampInt').2
    have hGapNorm := hPhysicalGap w j
    have hDens {f : ℝ → ℝ} :
        (∫ a in active, f a * (annX a ^ 2 + annY a ^ 2) ∂ν[a₀]) =
        ∫ a in active, f a * (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀] := by
      apply integral_congr_ae
      filter_upwards [hAeX, hAeY] with a hx hy
      rw [hx, hy]
    rw [hDens] at hRampNorm
    have hLowNorm : (if j = 0 then 0 else
      adjointLowNorm H (levelCoordinateTest (physicalLevelWeightedTest
        (smoothLevel (100 * δ) (δ / 32) A t j)
        (physicalLevelCutoffDifference r H g (levelTransitionLo K width)
          (levelTransitionHi K width) A j w)))) ^ 2 ≤
      ∫ a in active, Low (N a) * H a ^ (6 : ℕ) *
        (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
          lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂ν[a₀] := by
      rw [max_comm 1 j, hDens] at hlo
      split_ifs with hj
      · simpa only [hj, ite_true, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hlo
      · simpa only [hj, ite_false] using hlo
    have hco' := hco.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (hcomm.trans_eq (add_comm _ _))) le_rfl) (hk j))
    simp only [← add_assoc] at hco'
    rw [Lp.norm_toLp, hUw]
    have hresult := graphJoin_level_sq_le_of_delayed_ramp hs hh hh₁.le hδ.le ha₀ hX hY hbudget
      (fun n ↦ zero_le_one.trans (hLow n)) hRamp hGapCost j
      (add_nonneg lpNorm_nonneg lpNorm_nonneg) (hk j) (zero_le_one.trans (hL j))
      (fun i hi ↦ (hStage i j hi).trans (hSB i))
      hco' hForce hGapNorm hRampNorm hLowNorm
    rw [Lp.norm_toLp] at hresult
    exact hresult)
  exact ⟨Bvec, hBvec, hg, G, fun _ _ ↦ rfl, hG, hZero, hRefl, hPair⟩

end NLW
