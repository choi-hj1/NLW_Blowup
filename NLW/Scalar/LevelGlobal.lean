module

public import NLW.Scalar.LevelAbsorption
public import NLW.Scalar.LevelDelay
public import NLW.Scalar.LevelReconstruction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Global weighted test estimate

The compact time range cuts off the telescoping sum. The same delayed stage
count controls its reconstruction budget, the separated tails and the
individual level errors. Fubini identifies the resulting energies with
spacetime `Lp` norms.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace NLW

section Spacetime

variable {α β V : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup V] {μ : Measure α} {ν : Measure β}

private theorem lpNorm_two_sq_eq_integral_of_aeStronglyMeasurable {f : β → V}
    (hf : AEStronglyMeasurable f ν) :
    lpNorm f 2 ν ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 ∂ν := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- The squared spatial slice norms are time integrable and recover the
squared spacetime norm. -/
theorem integrable_lpNorm_two_sq_and_integral_eq [SFinite μ] [SFinite ν] {f : α × β → V}
    (hf : MemLp f 2 (μ.prod ν)) :
    Integrable (fun a ↦ lpNorm (fun ξ ↦ f (a, ξ)) 2 ν ^ 2) μ ∧
      (∫ a, lpNorm (fun ξ ↦ f (a, ξ)) 2 ν ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  have hsq : Integrable (fun z ↦ ‖f z‖ ^ 2) (μ.prod ν) :=
    hf.integrable_norm_pow two_ne_zero
  have hslice : (fun a ↦ ∫ ξ, ‖f (a, ξ)‖ ^ 2 ∂ν) =ᵐ[μ]
      (fun a ↦ lpNorm (fun ξ ↦ f (a, ξ)) 2 ν ^ 2) :=
    hf.aestronglyMeasurable.prodMk_left.mono fun _ ha ↦
      (lpNorm_two_sq_eq_integral_of_aeStronglyMeasurable ha).symm
  refine ⟨hsq.integral_prod_left.congr hslice, ?_⟩
  rw [← integral_congr_ae hslice, ← integral_prod _ hsq, Lp.norm_toLp]
  exact (lpNorm_two_sq_eq_integral_of_aeStronglyMeasurable hf.aestronglyMeasurable).symm

end Spacetime

section CutoffPair

variable {β V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Apply the two spatial multipliers to a cutoff field and its time derivative. -/
@[expose] noncomputable def levelCutoffPair
    (field velocity : V →ₗ[ℝ] (β → E)) (f : ℝ → V) (a : ℝ) :
    β → WithLp 2 (E × E) :=
  fun ξ ↦ WithLp.toLp 2 (field (f a) ξ, velocity (deriv f a) ξ)

/-- The difference of cutoff pairs uses the derivative of the cutoff difference. -/
theorem levelCutoffPair_sub {field velocity : V →ₗ[ℝ] (β → E)} {f g : ℝ → V}
    {a : ℝ} (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g a) :
    levelCutoffPair field velocity f a - levelCutoffPair field velocity g a =
      levelCutoffPair field velocity (fun b ↦ f b - g b) a := by
  have hderiv : deriv (fun b ↦ f b - g b) a = deriv f a - deriv g a :=
    (hf.hasDerivAt.sub hg.hasDerivAt).deriv
  funext ξ
  simp only [levelCutoffPair, Pi.sub_apply, hderiv, map_sub, ← WithLp.toLp_sub, Prod.sub_def]

/-- A smooth activation and the derivative of its product with the spatial
cutoff field both vanish strictly before the stage starts. -/
theorem levelCutoffPair_eq_zero_of_lt_stageStart {field velocity : V →ₗ[ℝ] (β → E)}
    {f : ℝ → V} {A a : ℝ} (hA : 0 < A) (ha : a < A - Real.sqrt A) :
    levelCutoffPair field velocity
      (fun b ↦ levelActivation (Real.sqrt A) (b - (A - Real.sqrt A)) • f b) a = 0 := by
  have hz (b : ℝ) (hb : b < A - Real.sqrt A) :
      levelActivation (Real.sqrt A) (b - (A - Real.sqrt A)) • f b = 0 := by
    rw [levelActivation_eq_zero (Real.sqrt_pos.mpr hA) (sub_nonpos.mpr hb.le), zero_smul]
  have hloc : (fun b ↦ levelActivation (Real.sqrt A) (b - (A - Real.sqrt A)) • f b)
      =ᶠ[nhds a] (fun _ ↦ (0 : V)) :=
    (eventually_lt_nhds ha).mono hz
  have hderiv := ((hasDerivAt_const a (0 : V)).congr_of_eventuallyEq hloc).deriv
  funext ξ
  simp only [levelCutoffPair, hz a ha, hderiv, map_zero, Pi.zero_apply]
  rfl

end CutoffPair

/-- The number of delayed transitions that have started by time `a`. -/
@[expose] noncomputable def delayedLevelCount (A : ℕ → ℝ)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (a : ℝ) : ℕ :=
  (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a).card

/-- The active count is monotone in time. -/
theorem monotone_delayedLevelCount {A : ℕ → ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) :
    Monotone (delayedLevelCount A hB) :=
  fun _ _ hab ↦ Finset.card_le_card fun _ hi ↦
    mem_sourceActiveLevels.mpr ((mem_sourceActiveLevels.mp hi).trans hab)

/-- The common envelope of the individual level errors. A transition cost
occurs only up to its center, since the current stage starts at its left endpoint. -/
@[expose] noncomputable def delayedLevelError (A S : ℕ → ℝ) (h δ : ℝ)
    (n : ℕ) (a : ℝ) : ℝ :=
  S (n - 1) * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) +
    if a ≤ A (n - 1) then
      S (n - 1) * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A (n - 1))) ^ 2
    else 0

/-- The field component of an L² field-velocity pair belongs to L². -/
theorem memLp_level_fst {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] {μ : Measure Z} {f : Z → WithLp 2 (E × E)}
    (hf : MemLp f 2 μ) : MemLp (fun z ↦ (f z).fst) 2 μ :=
  hf.of_le (Continuous.comp_aestronglyMeasurable
      (WithLp.continuous_fst (p := 2) (α := E) (β := E)) hf.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ WithLp.norm_fst_le E (f z))

/-- The velocity component of an L² field-velocity pair belongs to L². -/
theorem memLp_level_snd {Z E : Type*} [MeasurableSpace Z]
    [NormedAddCommGroup E] {μ : Measure Z} {f : Z → WithLp 2 (E × E)}
    (hf : MemLp f 2 μ) : MemLp (fun z ↦ (f z).snd) 2 μ :=
  hf.of_le (Continuous.comp_aestronglyMeasurable
      (WithLp.continuous_snd (p := 2) (α := E) (β := E)) hf.aestronglyMeasurable)
    (ae_of_all _ fun z ↦ WithLp.norm_snd_le E (f z))

private theorem memLp_level_bad {β E : Type*} [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ν : Measure β}
    {L F F₀ : ℝ} {Fplus : β → ℝ} {u : β → E}
    (hL : 0 < L) (hFplus : Measurable Fplus) (hbase : ∀ ξ, F₀ ≤ Fplus ξ)
    (hu : MemLp u 2 ν) : MemLp (levelBadOutput L F Fplus u) 2 ν := by
  have hm : Measurable (fun ξ ↦ L ^ (-1 / 4 : ℝ) * Real.exp (-Fplus ξ)) :=
    measurable_const.mul (Real.measurable_exp.comp hFplus.neg)
  have hdom (ξ : β) :
      ‖levelWeightedOutput L Fplus u ξ‖ ≤ ‖(L ^ (-1 / 4 : ℝ) * Real.exp (-F₀)) • u ξ‖ := by
    rw [levelWeightedOutput, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (hbase ξ)))
        (Real.rpow_nonneg hL.le _)) (norm_nonneg _)
  have hW : MemLp (levelWeightedOutput L Fplus u) 2 ν :=
    (hu.const_smul (L ^ (-1 / 4 : ℝ) * Real.exp (-F₀))).of_le
      (hm.aestronglyMeasurable.smul hu.aestronglyMeasurable) (ae_of_all _ hdom)
  exact hW.indicator (measurableSet_lt hFplus measurable_const).nullMeasurableSet

section Bound

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν]
variable {A t K D S C hShift : ℕ → ℝ} {h δ T : ℝ}
variable {hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop}
variable {time : α → ℝ}
variable {F : ℕ → α → ℝ} {Fplus Fminus : α → β → ℝ}
variable {q : ℕ → α → β → WithLp 2 (E × E)} {U : α → β → E}

local notation "nₐ" => (fun a ↦ delayedLevelCount A hB (time a))
local notation "J" => (delayedLevelCount A hB T)
local notation "ℓₐ" => (fun a ↦ levelDelayLog h δ (time a))
local notation "hₐ" => (fun a ↦ sourceScheduleScale h δ (time a))
local notation "uⱼ" => (fun j a ↦ q j a - q (j + 1) a)
local notation "v" => (fun j (z : α × β) ↦ Real.exp (-F j (Prod.fst z)) • uⱼ j (Prod.fst z) (Prod.snd z))
local notation "w" => (fun (z : α × β) ↦ levelWeightedOutput (ℓₐ (Prod.fst z)) (Fplus (Prod.fst z)) (q 0 (Prod.fst z)) (Prod.snd z))
local notation "g" => (fun (z : α × β) ↦ Real.exp (-Fminus (Prod.fst z) (Prod.snd z)) • U (Prod.fst z) (Prod.snd z))
local notation "xₐ" => (fun a ↦ lpNorm (levelWeightedOutput (ℓₐ a) (Fplus a) (q 0 a)) 2 ν)
local notation "yₐ" => (fun a ↦ lpNorm (fun ξ ↦ g (a, ξ)) 2 ν)
local notation "e" => (fun a ↦ delayedLevelError A S h δ (nₐ a) (time a))
local notation "R" => (fun n : ℕ ↦ 4 * ((n : ℝ) + 1) ^ 2 * C n ^ 2)

/-- On a common delayed schedule, separated tails and the individual level
inequalities give the global weighted test bound. The field and velocity of
each time-localized cutoff are supplied together in `q`. The base cutoff
`q 0` is the original test pair, and each later cutoff vanishes before it
starts. The delay hypotheses are supplied by `exists_level_delay_initial_scale`
and `exists_level_delays`. The pair estimate and the separate component estimates use genuine
spacetime `Lp` norms, with constants independent of the upper test time. -/
theorem weighted_test_bound_of_delayed_levels
    (htime : Measurable time) (htime₀ : ∀ a, 0 ≤ time a) (htimeT : ∀ a, time a ≤ T)
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hD : ∀ j, 1 ≤ D j)
    (hK : ∀ i, 0 ≤ K i) (hS : ∀ i, 1 ≤ S i) (hShift_pos : ∀ i, 0 < hShift i)
    (hR : ∀ i, R (i + 1) ≤ S i)
    (hA : ∀ i, 4 < A i) (hhalf : ∀ i, A i / 2 ≤ A i - Real.sqrt (A i))
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0)
    (hlog : ∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) <
        levelDelayLog h δ (A i / 2))
    (hcost : ∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)
    (hFplus : ∀ a, Measurable (Fplus a)) (hbase : ∀ a ξ, F 0 a ≤ Fplus a ξ)
    (hInactive : ∀ a i, time a < A i - Real.sqrt (A i) → q (i + 1) a = 0)
    (hq : ∀ a j, MemLp (q j a) 2 ν)
    (hw : MemLp w 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (hv : ∀ j ≤ J, MemLp (v j) 2 (μ.prod ν))
    (hTail : ∀ a j, j ≤ nₐ a → 0 < nₐ a →
      lpNorm (levelBadOutput (ℓₐ a) (F j a) (Fplus a) (q j a)) 2 ν +
        lpNorm (levelBadOutput (ℓₐ a) (F j a) (Fplus a) (q (j + 1) a)) 2 ν ≤
          C (nₐ a) * hₐ a ^ 3 * (xₐ a + yₐ a))
    (hlevel : ∀ j ≤ J,
      (lpNorm (fun z ↦ (v j z).fst) 2 (μ.prod ν) +
        lpNorm (fun z ↦ (v j z).snd) 2 (μ.prod ν)) ^ 2 ≤
          D j ^ 2 * ‖hg.toLp g‖ ^ 2 +
            ∫ a in {a | max j 1 ≤ nₐ a}, e a * (xₐ a ^ 2 + yₐ a ^ 2) ∂μ) :
    ‖hw.toLp w‖ ≤ ‖hg.toLp g‖ ∧
      ‖(memLp_level_fst hw).toLp (fun z ↦ (w z).fst)‖ ≤ ‖hg.toLp g‖ ∧
      ‖(memLp_level_fst hw).toLp (fun z ↦ (w z).fst)‖ +
        ‖(memLp_level_snd hw).toLp (fun z ↦ (w z).snd)‖ ≤ 2 * ‖hg.toLp g‖ := by
  have hN : ∀ a, nₐ a ≤ J := fun a ↦ monotone_delayedLevelCount hB (htimeT a)
  have hNm : Measurable nₐ := (monotone_delayedLevelCount hB).measurable.comp htime
  have hpre (a : α) (i : ℕ) (hi : nₐ a ≤ i) :
      time a < A i - Real.sqrt (A i) := by
    apply lt_of_not_ge
    intro ha
    have hm : i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB (time a) :=
      mem_sourceActiveLevels.mpr ha
    rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hgap), Finset.mem_range] at hm
    exact (not_lt_of_ge hi) hm
  have hsum (a : α) : (∑ j ∈ Finset.range (J + 1), uⱼ j a) = q 0 a := by
    funext ξ
    simpa only [Finset.sum_apply, Pi.sub_apply] using
      sum_level_cutoff_sub J (fun j ↦ q j a ξ) _ rfl
        (congrFun (hInactive a J (hpre a J (hN a))) ξ)
  have huInactive (a : α) (j : ℕ) (hj : nₐ a < j) : uⱼ j a = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
    change q (i + 1) a - q (i + 1 + 1) a = 0
    rw [hInactive a i (hpre a i (Nat.le_of_lt_succ hj)),
      hInactive a (i + 1) (hpre a (i + 1) hj.le), sub_zero]
  have hL (a : α) : 0 < ℓₐ a := by
    change 0 < levelDelayLog h δ (time a)
    rw [levelDelayLog_eq hh]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hδ.le (htime₀ a))
      (Real.log_pos ((one_lt_inv₀ hh).mpr hh₁))
  have hH (a : α) : 0 < hₐ a := mul_pos hh (Real.exp_pos _)
  have hH₁ (a : α) : hₐ a ≤ 1 := by
    have hexp : Real.exp (-δ * time a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (htime₀ a))
    exact (mul_le_of_le_one_right hh.le hexp).trans hh₁.le
  have hHm : Measurable hₐ :=
    measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul htime))
  have hLm : Measurable ℓₐ := by
    simp_rw [levelDelayLog_eq hh]
    exact (measurable_const.mul htime).add measurable_const
  have hindex : Measurable (fun a ↦ nₐ a - 1) :=
    (measurable_of_countable (fun n : ℕ ↦ n - 1)).comp hNm
  have hSm : Measurable (fun a ↦ S (nₐ a - 1)) :=
    (measurable_of_countable S).comp hindex
  have hAm : Measurable (fun a ↦ A (nₐ a - 1)) :=
    (measurable_of_countable A).comp hindex
  have hem : Measurable e := by
    unfold delayedLevelError
    exact (hSm.mul (hHm.pow_const _)).add
      (((hSm.mul (Real.continuous_sqrt.measurable.comp hLm)).div
        ((Real.continuous_sqrt.measurable.comp hAm).pow_const (2 : ℕ))).ite
          (measurableSet_le htime hAm) measurable_const)
  have hRm : Measurable (fun a ↦ R (nₐ a) * hₐ a ^ 2) :=
    ((measurable_of_countable R).comp hNm).mul (hHm.pow_const (2 : ℕ))
  have hbudget (a : α) : ℓₐ a ^ (-1 / 2 : ℝ) * levelReconstructionSum D (nₐ a) ≤ 1 := by
    have hlater (i : ℕ) : (levelReconstructionSum D (i + 1)) ^ 2 ≤
        levelDelayLog h δ (A i - Real.sqrt (A i)) := by
      have hl := ((le_max_right (K i ^ 16) _).trans (le_max_left _ _)).trans (hlog i).le
      rw [levelDelayLog_eq hh] at hl ⊢
      exact hl.trans (add_le_add (mul_le_mul_of_nonneg_left (hhalf i) hδ.le) le_rfl)
    simpa only [delayedLevelCount, neg_div] using
      level_reconstruction_bound_at_active_count hh hδ.le (hD 0) ht hB hgap
        hzero hlater (htime₀ a)
  have hsmall (a : α) (ha : 1 ≤ nₐ a) :
      (0 ≤ e a ∧ e a ≤ 1 / 10000) ∧
        (0 ≤ R (nₐ a) * hₐ a ^ 2 ∧ R (nₐ a) * hₐ a ^ 2 ≤ 1 / 10000) := by
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ha)
    have hm : i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB (time a) := by
      rw [sourceActiveLevels_eq_range hB (monotone_smoothStageStart ht hgap), Finset.mem_range]
      change i < nₐ a
      rw [hi]
      exact Nat.lt_succ_self i
    obtain ⟨_, _, hquarter, hsquare, _, hratio⟩ :=
      level_delay_stage_bounds hh hδ (hD 0) (hK i) (hS i) (hShift_pos i)
        (hA i) (hhalf i) (hlog i) (hcost i) (mem_sourceActiveLevels.mp hm)
    have heq : nₐ a - 1 = i := by rw [hi, Nat.succ_sub_one]
    have hcost_nonneg : 0 ≤ S i * Real.sqrt (ℓₐ a) / (Real.sqrt (A i)) ^ 2 :=
      div_nonneg (mul_nonneg (zero_le_one.trans (hS i)) (Real.sqrt_nonneg _)) (sq_nonneg _)
    constructor
    · unfold delayedLevelError
      simp only [heq]
      split_ifs with hai
      · exact ⟨add_nonneg (mul_nonneg (zero_le_one.trans (hS i))
          (Real.rpow_nonneg (hH a).le _)) hcost_nonneg,
          by linarith only [hquarter, hratio hai]⟩
      · exact ⟨add_nonneg (mul_nonneg (zero_le_one.trans (hS i))
          (Real.rpow_nonneg (hH a).le _)) le_rfl, by linarith only [hquarter]⟩
    · simp only [hi]
      exact ⟨by positivity, (mul_le_mul_of_nonneg_right (hR i) (sq_nonneg _)).trans
        (by linarith only [hsquare])⟩
  obtain ⟨hx, hXsq⟩ := integrable_lpNorm_two_sq_and_integral_eq hw
  obtain ⟨hy, hYsq⟩ := integrable_lpNorm_two_sq_and_integral_eq hg
  have hb (j : ℕ) (hj : j ≤ J) :=
    integrable_lpNorm_two_sq_and_integral_eq (memLp_level_fst (hv j hj))
  have hb' (j : ℕ) (hj : j ≤ J) :=
    integrable_lpNorm_two_sq_and_integral_eq (memLp_level_snd (hv j hj))
  let s : Set α := {a | 1 ≤ nₐ a}
  have hs : MeasurableSet s := measurableSet_le measurable_const hNm
  let err := fun a ↦ R (nₐ a) * hₐ a ^ 2 * (xₐ a ^ 2 + yₐ a ^ 2)
  have hErr : Integrable (s.indicator err) μ := by
    have hmajorant := (hx.add hy).const_mul (1 / 10000 : ℝ)
    refine hmajorant.mono_nonneg ((hRm.aestronglyMeasurable.mul
      (hx.add hy).aestronglyMeasurable).indicator hs) (ae_of_all _ fun a ↦ ?_)
      (ae_of_all _ fun a ↦ ?_)
    · by_cases ha : a ∈ s
      · rw [indicator_of_mem ha]
        exact mul_nonneg (hsmall a ha).2.1 (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · rw [indicator_of_notMem ha]
    · by_cases ha : a ∈ s
      · rw [indicator_of_mem ha]
        exact mul_le_mul_of_nonneg_right (hsmall a ha).2.2 (add_nonneg (sq_nonneg _) (sq_nonneg _))
      · rw [indicator_of_notMem ha]
        exact mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have herror (a : α) :
      levelReconstructionError (nₐ a) (C (nₐ a)) (hₐ a) (xₐ a) (yₐ a) = s.indicator err a := by
    by_cases ha : a ∈ s
    · rw [indicator_of_mem ha, levelReconstructionError, ite_eq_left (show 0 < nₐ a from ha)]
    · rw [indicator_of_notMem ha, levelReconstructionError, ite_eq_right (show ¬ 0 < nₐ a from ha)]
  have hweight (j : ℕ) : levelReconstructionWeight D j = levelWeight D j := rfl
  have htail (a : α) (j : ℕ) (hj : j ≤ nₐ a) (ha : 0 < nₐ a) :
      lpNorm (levelBadOutput (ℓₐ a) (F j a) (Fplus a) (uⱼ j a)) 2 ν ≤
        C (nₐ a) * hₐ a ^ 3 * (xₐ a + yₐ a) :=
    (lpNorm_levelBadOutput_sub_le (memLp_level_bad (hL a) (hFplus a) (hbase a) (hq a j))).trans
      (hTail a j hj ha)
  have hrec := level_reconstruction_integral (μ := μ) (ν := ν)
    (m := J) (N := nₐ) (L := ℓₐ) (H := hₐ) (Y := yₐ) (C := C)
    (d := levelWeight D) (F := F) (Fplus := Fplus) (u := uⱼ)
    hN huInactive hL (fun a ↦ (hH a).le) hH₁
    (fun j _ ↦ div_pos (by positivity) (zero_lt_one.trans_le (hD j)))
    (by simpa only [levelReconstructionSum, hweight] using hbudget)
    hFplus hbase (fun a j _ ↦ (hq a j).sub (hq a (j + 1)))
    (by simpa only [hsum] using htail) (by simpa only [hsum] using hx)
    (fun j hj ↦ (hb j hj).1) (fun j hj ↦ (hb' j hj).1)
    (by simpa only [hsum, herror] using hErr)
  simp_rw [hsum, herror, integral_indicator hs] at hrec
  have hfst (j : ℕ) (hj : j ≤ J) :
      Real.sqrt (∫ a, lpNorm (fun ξ ↦ (v j (a, ξ)).fst) 2 ν ^ 2 ∂μ) =
        lpNorm (fun z ↦ (v j z).fst) 2 (μ.prod ν) := by
    rw [(hb j hj).2, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp, ← toReal_eLpNorm]
  have hsnd (j : ℕ) (hj : j ≤ J) :
      Real.sqrt (∫ a, lpNorm (fun ξ ↦ (v j (a, ξ)).snd) 2 ν ^ 2 ∂μ) =
        lpNorm (fun z ↦ (v j z).snd) 2 (μ.prod ν) := by
    rw [(hb' j hj).2, Real.sqrt_sq (norm_nonneg _), Lp.norm_toLp, ← toReal_eLpNorm]
  have hsumB : (∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2 *
      (Real.sqrt (∫ a, lpNorm (fun ξ ↦ (v j (a, ξ)).fst) 2 ν ^ 2 ∂μ) +
        Real.sqrt (∫ a, lpNorm (fun ξ ↦ (v j (a, ξ)).snd) 2 ν ^ 2 ∂μ)) ^ 2) =
      ∑ j ∈ Finset.range (J + 1), levelWeight D j ^ 2 *
        (lpNorm (fun z ↦ (v j z).fst) 2 (μ.prod ν) +
          lpNorm (fun z ↦ (v j z).snd) 2 (μ.prod ν)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hfst j hj', hsnd j hj']
  change (∫ a, xₐ a ^ 2 ∂μ) ≤ _ at hrec
  rw [hXsq, hsumB] at hrec
  have hle : ‖hw.toLp w‖ ≤ ‖hg.toLp g‖ :=
    level_absorption (μ := μ) J (N := nₐ) (D := D)
      (E := fun _ a ↦ e a) (C := R) (H := hₐ) (x := xₐ) (y := yₐ)
      hNm (fun j _ ↦ hD j) hem hRm hx hy (norm_nonneg _) (norm_nonneg _) hXsq hYsq
      (fun a ha ↦ (hsmall a ha).1) (fun a ha ↦ (hsmall a ha).2)
      (fun j hj ↦ hlevel j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) hrec
  have hp : lpNorm w 2 (μ.prod ν) = ‖hw.toLp w‖ := (Lp.norm_toLp _ _).symm
  have h₁ := lpNorm_mono_real hw.norm (fun z ↦ WithLp.norm_fst_le E (w z))
  have h₂ := lpNorm_mono_real hw.norm (fun z ↦ WithLp.norm_snd_le E (w z))
  rw [lpNorm_norm hw.aestronglyMeasurable, hp] at h₁ h₂
  rw [← toReal_eLpNorm, ← Lp.norm_toLp _ (memLp_level_fst hw)] at h₁
  rw [← toReal_eLpNorm, ← Lp.norm_toLp _ (memLp_level_snd hw)] at h₂
  refine ⟨hle, h₁.trans hle, ?_⟩
  simpa only [two_mul] using add_le_add (h₁.trans hle) (h₂.trans hle)

end Bound

end NLW
