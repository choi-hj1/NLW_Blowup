module

public import NLW.Scalar.SourcePositive
public import Mathlib.MeasureTheory.Measure.Prod
import NLW.Scalar.GapSubsequence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Delayed source schedules

The stage starts at `A i - Real.sqrt (A i)`, and the positive-part increment
starts at `A i`. At any time only finitely many stages have started. Delaying each
stage gives the frequency cap throughout its active lifetime.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NLW

/-- The exponential scale used in the source norms. -/
@[expose] noncomputable def sourceScheduleScale (h δ a : ℝ) : ℝ :=
  h * Real.exp (-δ * a)

/-- The stage increment is `(δ / 32) * (a - A i)₊`. -/
@[expose] noncomputable def sourceStageIncrement (A : ℕ → ℝ) (δ : ℝ) (i : ℕ) (a : ℝ) : ℝ :=
  (δ / 32) * max (a - A i) 0

private theorem finite_source_active_set {B : ℕ → ℝ} (hB : Tendsto B atTop atTop) (a : ℝ) :
    {i | B i ≤ a}.Finite := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hB.eventually (eventually_ge_atTop (a + 1)))
  refine (finite_Iio_nat n).subset fun i hi ↦ mem_Iio.mpr (lt_of_not_ge fun hni ↦ ?_)
  exact (not_le_of_gt (lt_add_one a)) ((hn i hni).trans hi)

/-- The finite set of indices whose stage has started by time `a`. -/
noncomputable def sourceActiveLevels (B : ℕ → ℝ) (hB : Tendsto B atTop atTop)
    (a : ℝ) : Finset ℕ :=
  (finite_source_active_set hB a).toFinset

/-- Membership of a stage starts at its left endpoint, including equality. -/
@[simp] theorem mem_sourceActiveLevels {B : ℕ → ℝ} {hB : Tendsto B atTop atTop}
    {a : ℝ} {i : ℕ} : i ∈ sourceActiveLevels B hB a ↔ B i ≤ a := by
  unfold sourceActiveLevels
  exact Set.Finite.mem_toFinset _

/-- The increment extended by zero off its active set is measurable whenever
each stage starts no later than its increment. -/
theorem measurable_sourceStageIncrement_active {A B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hBA : ∀ i, B i ≤ A i) (δ : ℝ) (i : ℕ) :
    Measurable (fun a ↦ if i ∈ sourceActiveLevels B hB a then sourceStageIncrement A δ i a else 0) := by
  have hcont : Continuous (sourceStageIncrement A δ i) := by
    unfold sourceStageIncrement
    fun_prop
  convert hcont.measurable using 1
  funext a
  by_cases ha : i ∈ sourceActiveLevels B hB a
  · exact ite_eq_left ha
  · have hlt : a < B i := lt_of_not_ge (fun h ↦ ha (mem_sourceActiveLevels.mpr h))
    rw [ite_eq_right ha, sourceStageIncrement, max_eq_right (sub_nonpos.mpr (hlt.le.trans (hBA i))),
      mul_zero]

/-- The logarithm of the inverse scale is affine in time. -/
theorem log_inv_sourceScheduleScale {h δ : ℝ} (hh : 0 < h) (a : ℝ) :
    Real.log (sourceScheduleScale h δ a)⁻¹ = δ * a + Real.log h⁻¹ := by
  rw [sourceScheduleScale, Real.log_inv, Real.log_inv, Real.log_mul hh.ne' (Real.exp_pos _).ne',
    Real.log_exp]
  ring

/-- Delays can meet arbitrary stagewise lower bounds and the explicit bound
from the gap centers, even at the earlier start of each transition. -/
theorem exists_source_schedule_delays (K t b : ℕ → ℝ) (h δ : ℝ)
    (ht : ∀ i, 0 < t i) :
    ∃ A : ℕ → ℝ, (∀ i, 0 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      ∀ i, max (b i) ((K i ^ 16 - Real.log h⁻¹) / δ) ≤ A i - Real.sqrt (A i) :=
  exists_separated_transition_delays t _ ht

/-- On a nonnegative time slice, the delay inequality gives all three
bounds simultaneously for every active index. -/
theorem source_schedule_active_bounds {A B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hA : ∀ i, 0 ≤ A i) {K : ℕ → ℝ} {h δ a : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B i) :
    ∀ i ∈ sourceActiveLevels B hB a,
      0 ≤ sourceStageIncrement A δ i a ∧
      sourceStageIncrement A δ i a ≤ δ * a / 32 ∧
      sourceStageIncrement A δ i a ≤ Real.log (sourceScheduleScale h δ a)⁻¹ / 32 ∧
      K i ≤ Real.log (sourceScheduleScale h δ a)⁻¹ ^ (1 / 16 : ℝ) := by
  intro i hi
  have hν : 0 ≤ δ / 32 := div_nonneg hδ.le (by norm_num)
  have hinc : sourceStageIncrement A δ i a ≤ δ * a / 32 := calc
    _ ≤ (δ / 32) * a :=
      mul_le_mul_of_nonneg_left (max_le (sub_le_self _ (hA i)) ha) hν
    _ = _ := by ring
  have hlog : 0 ≤ Real.log h⁻¹ := Real.log_nonneg ((one_le_inv₀ hh).mpr hh₁)
  have hbound : K i ^ 16 ≤ δ * a + Real.log h⁻¹ := by
    have hm := (div_le_iff₀ hδ).mp ((hdelay i).trans (mem_sourceActiveLevels.mp hi))
    linarith only [hm]
  refine ⟨mul_nonneg hν (le_max_right _ _), hinc, ?_, ?_⟩
  · rw [log_inv_sourceScheduleScale hh]
    exact hinc.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hlog) (by norm_num))
  · rw [log_inv_sourceScheduleScale hh]
    by_cases hKi : 0 ≤ K i
    · calc
        K i = (K i ^ (16 : ℕ)) ^ (1 / 16 : ℝ) := by
          simpa only [one_div, Nat.cast_ofNat] using
            (Real.pow_rpow_inv_natCast hKi (by decide : (16 : ℕ) ≠ 0)).symm
        _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hKi 16) hbound (by norm_num)
    · exact (le_of_not_ge hKi).trans
        (Real.rpow_nonneg (add_nonneg (mul_nonneg hδ.le ha) hlog) _)

/-- Every product with the time measure restricted to `(t, ∞)` lies above
`t` almost everywhere in its time coordinate. -/
theorem ae_time_gt_on_late_product (μ : Measure ℝ) (ρ : Measure Space) (t : ℝ) :
    ∀ᵐ z ∂(μ.restrict (Ioi t)).prod ρ, t < z.1 :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)

/-- The three active-stage bounds hold jointly almost everywhere for any
late-time product measure. -/
theorem ae_source_schedule_active_bounds {A B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hA : ∀ i, 0 ≤ A i) {K : ℕ → ℝ} {h δ t : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht : 0 ≤ t)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B i)
    (μ : Measure ℝ) (ρ : Measure Space) :
    ∀ᵐ z ∂(μ.restrict (Ioi t)).prod ρ, ∀ i ∈ sourceActiveLevels B hB z.1,
      0 ≤ sourceStageIncrement A δ i z.1 ∧
      sourceStageIncrement A δ i z.1 ≤ δ * z.1 / 32 ∧
      sourceStageIncrement A δ i z.1 ≤ Real.log (sourceScheduleScale h δ z.1)⁻¹ / 32 ∧
      K i ≤ Real.log (sourceScheduleScale h δ z.1)⁻¹ ^ (1 / 16 : ℝ) :=
  (ae_time_gt_on_late_product μ ρ t).mono fun _ hz ↦
    source_schedule_active_bounds hB hA hh hh₁ hδ (ht.trans hz.le) hdelay

/-- One choice of separated delays gives the increment bounds and threshold cap
on every late-time product measure. The prescribed lower bounds can depend on
the stage index. -/
theorem exists_source_schedule_with_ae_active_bounds (K t b : ℕ → ℝ) {h δ : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) :
    ∃ (A : ℕ → ℝ) (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, max (b i) ((K i ^ 16 - Real.log h⁻¹) / δ) ≤ A i - Real.sqrt (A i)) ∧
      ∀ (a₀ : ℝ) (_ : 0 ≤ a₀) (μ : Measure ℝ) (ρ : Measure Space),
        ∀ᵐ z ∂(μ.restrict (Ioi a₀)).prod ρ,
          ∀ i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB z.1,
            0 ≤ sourceStageIncrement A δ i z.1 ∧
            sourceStageIncrement A δ i z.1 ≤ δ * z.1 / 32 ∧
            sourceStageIncrement A δ i z.1 ≤ Real.log (sourceScheduleScale h δ z.1)⁻¹ / 32 ∧
            K i ≤ Real.log (sourceScheduleScale h δ z.1)⁻¹ ^ (1 / 16 : ℝ) := by
  obtain ⟨A, hpos, hmono, hlim, hB, hgap, hdelay⟩ :=
    exists_source_schedule_delays K t b h δ ht
  refine ⟨A, hB, hpos, hmono, hlim, hgap, hdelay, fun a₀ ha₀ μ ρ ↦ ?_⟩
  exact ae_source_schedule_active_bounds hB (fun i ↦ (hpos i).le) hh hh₁ hδ ha₀
    (fun i ↦ (le_max_right _ _).trans (hdelay i)) μ ρ

private theorem measurable_sourceScheduleScale (h δ : ℝ) :
    Measurable (sourceScheduleScale h δ) := by
  apply Continuous.measurable
  unfold sourceScheduleScale
  fun_prop

private theorem sourceScheduleScale_mem_Ioo {h δ a : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 < a) :
    sourceScheduleScale h δ a ∈ Ioo (0 : ℝ) 1 := by
  have he : Real.exp (-δ * a) < 1 := by
    rw [Real.exp_lt_one_iff, neg_mul]
    exact neg_neg_of_pos (mul_pos hδ ha)
  exact ⟨mul_pos hh (Real.exp_pos _),
    ((mul_lt_mul_of_pos_left he hh).trans_le (by simpa only [mul_one] using hh₁))⟩

/-- The Fourier threshold weight of the stage schedule is jointly measurable
and strictly positive at every frequency, for any fixed threshold factor. -/
theorem measurable_pos_source_schedule_thresholdWeight {A B : ℕ → ℝ}
    (hB : Tendsto B atTop atTop) (hBA : ∀ i, B i ≤ A i)
    (K : ℕ → ℝ) {F₀ : ℝ → ℝ} (hF₀ : Measurable F₀) (h δ s : ℝ) :
    let W := fun z : ℝ × Space ↦
      thresholdWeight (sourceActiveLevels B hB z.1) K (fun i ↦ sourceStageIncrement A δ i z.1)
        (F₀ z.1) s (sourceScheduleScale h δ z.1) (japaneseBracket z.2)
    Measurable W ∧ ∀ z, 0 < W z := by
  intro W
  refine ⟨?_, fun _ ↦ Real.exp_pos _⟩
  exact measurable_thresholdWeight_of_finite_levels
    (fun z : ℝ × Space ↦ sourceActiveLevels B hB z.1) K s
    (Δ := fun i z ↦ sourceStageIncrement A δ i z.1)
    (fun i ↦ (measurable_sourceStageIncrement_active hB hBA δ i).comp measurable_fst)
    (hF₀.comp measurable_fst) ((measurable_sourceScheduleScale h δ).comp measurable_fst)
    ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd)

/-- The full-frequency and high-frequency source multipliers are jointly
measurable. At positive times the first is strictly positive and the second
is strictly positive exactly on the high-frequency set. -/
theorem source_schedule_weights_measurable_pos {A B : ℕ → ℝ}
    (hB : Tendsto B atTop atTop) (hBA : ∀ i, B i ≤ A i)
    (K : ℕ → ℝ) {F₀ : ℝ → ℝ} (hF₀ : Measurable F₀)
    {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (C : ℝ) :
    let H := sourceScheduleScale h δ
    let W := sourcePlusWeight (sourceActiveLevels B hB) K (sourceStageIncrement A δ) F₀ H C
    let f := sourceFullExponent (sourceActiveLevels B hB) (sourceStageIncrement A δ) F₀
    let w₀ := fun z : ℝ × Space ↦ sourceTimeWeight H z.1 * (W z * (japaneseBracket z.2)⁻¹)
    let wHigh := (sourceHighSet H).indicator (fun z ↦
      sourceTimeWeight H z.1 * (Real.exp (f z.1) * (H z.1 ^ 20 * japaneseBracket z.2 ^ 3)))
    Measurable w₀ ∧ Measurable wHigh ∧
      ∀ z, 0 < z.1 → 0 < w₀ z ∧ (0 < wHigh z ↔ z ∈ sourceHighSet H) := by
  intro H W f w₀ wHigh
  have hH : Measurable H := measurable_sourceScheduleScale h δ
  have hHz : Measurable (fun z : ℝ × Space ↦ H z.1) := hH.comp measurable_fst
  have hf : Measurable f := measurable_sourceFullExponent _
    (measurable_sourceStageIncrement_active hB hBA δ) hF₀
  have hW : Measurable W ∧ ∀ z, 0 < W z :=
    measurable_pos_source_schedule_thresholdWeight hB hBA K hF₀ h δ C⁻¹
  have hfreq : Measurable (fun z : ℝ × Space ↦ japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have htime : Measurable (fun z : ℝ × Space ↦ sourceTimeWeight H z.1) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp hHz.inv)
  refine ⟨htime.mul (hW.1.mul hfreq.inv), ?_, ?_⟩
  · exact (htime.mul ((Real.continuous_exp.measurable.comp (hf.comp measurable_fst)).mul
        ((hHz.pow_const 20).mul (hfreq.pow_const 3)))).indicator (measurableSet_sourceHighSet hH)
  · intro z hz
    have hs := sourceScheduleScale_mem_Ioo hh hh₁ hδ hz
    have ht : 0 < sourceTimeWeight H z.1 := sourceTimeWeight_pos hs.1 hs.2
    have hj := japaneseBracket_pos z.2
    refine ⟨mul_pos ht (mul_pos (hW.2 z) (inv_pos.mpr hj)), ?_⟩
    change 0 < Set.indicator _ _ z ↔ _
    by_cases hmem : z ∈ sourceHighSet H
    · rw [Set.indicator_of_mem hmem]
      exact ⟨fun _ ↦ hmem, fun _ ↦ mul_pos ht (mul_pos (Real.exp_pos _)
        (mul_pos (pow_pos hs.1 _) (pow_pos hj _)))⟩
    · rw [Set.indicator_of_notMem hmem]
      exact ⟨fun hpos ↦ (lt_irrefl _ hpos).elim, fun hm ↦ (hmem hm).elim⟩

/-- For the delayed schedule, the fourth-order weighted profile controls the
two source terms on every late-time product, with constant two. -/
theorem sourceX_le_two_of_memLp_d4_source_schedule
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (hA : ∀ i, 0 ≤ A i) (hBA : ∀ i, B i ≤ A i)
    {K : ℕ → ℝ} {h δ t C : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (ht : 0 ≤ t) (hC : 1 ≤ C)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ B i)
    (μ : Measure ℝ) (ρ : Measure Space) {F₀ : ℝ → ℝ} (hF₀ : Measurable F₀)
    {F : ℝ × Space → E} :
    let μlate := (μ.restrict (Ioi t)).prod ρ
    let H := sourceScheduleScale h δ
    let W := sourcePlusWeight (sourceActiveLevels B hB) K (sourceStageIncrement A δ) F₀ H C
    let f := sourceFullExponent (sourceActiveLevels B hB) (sourceStageIncrement A δ) F₀
    AEStronglyMeasurable F μlate →
    MemLp (sourceD4Profile H W F) 2 μlate →
    MemLp (sourceX0Profile H W F) 2 μlate ∧ MemLp (sourceHighProfile H f F) 2 μlate ∧
      sourceX μlate H f W F ≤ 2 * lpNorm (sourceD4Profile H W F) 2 μlate := by
  intro μlate H W f hF hD
  have hscale : ∀ᵐ z ∂μlate, 0 < H z.1 ∧ H z.1 ≤ 1 := by
    filter_upwards [ae_time_gt_on_late_product μ ρ t] with z hz
    have hs := sourceScheduleScale_mem_Ioo hh hh₁ hδ (ht.trans_lt hz)
    exact ⟨hs.1, hs.2.le⟩
  have hthreshold : ∀ᵐ z ∂μlate, ∀ i ∈ sourceActiveLevels B hB z.1,
      C⁻¹ * K i ≤ (H z.1)⁻¹ := by
    filter_upwards [hscale, ae_source_schedule_active_bounds hB hA hh hh₁ hδ ht hdelay μ ρ]
      with z hs hbounds
    exact fun i hi ↦ source_threshold_le_inv_of_le_log_rpow hC hs.1 hs.2 (hbounds i hi).2.2.2
  exact sourceX_le_two_of_memLp_d4 _ K _ C (measurable_sourceScheduleScale h δ) hF₀
    (measurable_sourceStageIncrement_active hB hBA δ) hF hscale hthreshold hD

end NLW
