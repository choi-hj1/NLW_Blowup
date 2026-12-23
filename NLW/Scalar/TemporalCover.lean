module

public import NLW.Scalar.SourceSchedule
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.SuccPred.IntervalSucc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time intervals and shellwise cells for the source schedule

The half-open intervals partition the open time tail. Each dyadic shell has
its own finite equal subdivision of each time interval.
-/

public section

open Filter Set
open scoped Function

namespace NLW

/-- The consecutive endpoints of the source time intervals. -/
@[expose] noncomputable def sourceTimeNode (h δ a : ℝ) : ℕ → ℝ
  | 0 => a
  | m + 1 => sourceTimeNode h δ a m + 2 * sourceScheduleScale h δ (sourceTimeNode h δ a m)

/-- The grid begins at the starting time. -/
@[simp] theorem sourceTimeNode_zero (h δ a : ℝ) : sourceTimeNode h δ a 0 = a := rfl

/-- The next endpoint is two local scales to the right. -/
theorem sourceTimeNode_succ (h δ a : ℝ) (m : ℕ) :
    sourceTimeNode h δ a (m + 1) =
      sourceTimeNode h δ a m + 2 * sourceScheduleScale h δ (sourceTimeNode h δ a m) := rfl

/-- The interval between consecutive source time nodes, including its right endpoint. -/
@[expose] noncomputable def sourceTimeInterval (h δ a : ℝ) (m : ℕ) : Set ℝ :=
  Ioc (sourceTimeNode h δ a m) (sourceTimeNode h δ a (m + 1))

variable {h δ a : ℝ}

private theorem scale_pos (hh : 0 < h) (t : ℝ) : 0 < sourceScheduleScale h δ t :=
  mul_pos hh (Real.exp_pos _)

private theorem scale_antitone (hh : 0 < h) (hδ : 0 ≤ δ) :
    Antitone (sourceScheduleScale h δ) := by
  intro s t hst
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp_of_le (mul_le_mul_of_nonpos_left hst (neg_nonpos.mpr hδ))) hh.le

/-- Positive source scales give strictly increasing time nodes. -/
theorem strictMono_sourceTimeNode (hh : 0 < h) : StrictMono (sourceTimeNode h δ a) :=
  strictMono_nat_of_lt_succ fun m ↦ by
    rw [sourceTimeNode_succ]
    exact lt_add_of_pos_right _ (mul_pos (by norm_num) (scale_pos hh _))

private theorem not_bddAbove_sourceTimeNode (hh : 0 < h) (hδ : 0 ≤ δ) :
    ¬ BddAbove (range (sourceTimeNode h δ a)) := by
  rintro ⟨B, hB⟩
  have hbound (m : ℕ) : sourceTimeNode h δ a m ≤ B := hB (mem_range_self m)
  have hc : 0 < 2 * sourceScheduleScale h δ B :=
    mul_pos (by norm_num) (scale_pos hh B)
  have hgrow (m : ℕ) :
      a + (m : ℝ) * (2 * sourceScheduleScale h δ B) ≤ sourceTimeNode h δ a m := by
    induction m with
    | zero => simp only [Nat.cast_zero, zero_mul, add_zero, sourceTimeNode_zero, le_rfl]
    | succ m ih =>
      have hs := scale_antitone hh hδ (hbound m)
      rw [Nat.cast_succ, sourceTimeNode_succ]
      linarith only [ih, hs]
  obtain ⟨m, hm⟩ := exists_nat_gt ((B - a) / (2 * sourceScheduleScale h δ B))
  have hm' := (div_lt_iff₀ hc).mp hm
  linarith only [hm', hgrow m, hbound m]

/-- The source time nodes tend to infinity. -/
theorem tendsto_sourceTimeNode (hh : 0 < h) (hδ : 0 ≤ δ) :
    Tendsto (sourceTimeNode h δ a) atTop atTop := by
  apply tendsto_atTop_atTop_of_monotone (strictMono_sourceTimeNode hh).monotone
  intro B
  by_contra! hB
  exact not_bddAbove_sourceTimeNode (a := a) hh hδ
    ⟨B, fun _ ⟨m, hm⟩ ↦ hm ▸ (hB m).le⟩

/-- The source time intervals cover exactly the open tail from the starting time. -/
theorem iUnion_sourceTimeInterval (hh : 0 < h) (hδ : 0 ≤ δ) :
    ⋃ m, sourceTimeInterval h δ a m = Ioi a := by
  have hcover := iUnion_Ioc_map_succ_eq_Ioi (f := sourceTimeNode h δ a)
    (fun m ↦ (strictMono_sourceTimeNode hh).monotone (bot_le : ⊥ ≤ m))
    (not_bddAbove_sourceTimeNode hh hδ)
  change (⋃ m, sourceTimeInterval h δ a m) = Ioi (sourceTimeNode h δ a 0) at hcover
  simpa only [sourceTimeNode_zero] using hcover

/-- Distinct source time intervals are disjoint, including at their endpoints. -/
theorem pairwiseDisjoint_sourceTimeInterval (hh : 0 < h) :
    Pairwise (Disjoint on sourceTimeInterval h δ a) :=
  (strictMono_sourceTimeNode hh).monotone.pairwise_disjoint_on_Ioc_succ

/-- Every source time interval is Borel measurable. -/
theorem measurableSet_sourceTimeInterval (h δ a : ℝ) (m : ℕ) :
    MeasurableSet (sourceTimeInterval h δ a m) := measurableSet_Ioc

/-- The ratio of the left endpoint scale to the current scale is between one
and two throughout each interval when the initial scale is sufficiently small. -/
theorem sourceTimeInterval_scale_ratio (hh : 0 < h) (hδ : 0 ≤ δ)
    (ha : 2 * δ * sourceScheduleScale h δ a ≤ Real.log 2)
    {m : ℕ} {t : ℝ} (ht : t ∈ sourceTimeInterval h δ a m) :
    1 ≤ sourceScheduleScale h δ (sourceTimeNode h δ a m) / sourceScheduleScale h δ t ∧
      sourceScheduleScale h δ (sourceTimeNode h δ a m) / sourceScheduleScale h δ t ≤ 2 := by
  change sourceTimeNode h δ a m < t ∧ t ≤ sourceTimeNode h δ a (m + 1) at ht
  constructor
  · exact (one_le_div (scale_pos hh t)).mpr (scale_antitone hh hδ ht.1.le)
  · have haₘ : a ≤ sourceTimeNode h δ a m := by
      rw [← sourceTimeNode_zero h δ a]
      exact (strictMono_sourceTimeNode hh).monotone (Nat.zero_le m)
    have hscale := mul_le_mul_of_nonneg_left (scale_antitone hh hδ haₘ)
      (show 0 ≤ 2 * δ by positivity)
    have ht' := ht.2
    rw [sourceTimeNode_succ] at ht'
    have hdist : t - sourceTimeNode h δ a m ≤
        2 * sourceScheduleScale h δ (sourceTimeNode h δ a m) :=
      sub_le_iff_le_add.mpr (by simpa only [add_comm] using ht')
    have hstep := mul_le_mul_of_nonneg_left hdist hδ
    have hexp : δ * (t - sourceTimeNode h δ a m) ≤ Real.log 2 := by
      linarith only [hstep, hscale, ha]
    calc
      _ = Real.exp (δ * (t - sourceTimeNode h δ a m)) := by
        unfold sourceScheduleScale
        rw [mul_div_mul_left _ _ hh.ne', ← Real.exp_sub]
        congr 1
        ring
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp_of_le hexp
      _ = 2 := Real.exp_log (by norm_num)

/-- Positive exponential decay ensures the initial-scale condition for every
sufficiently late starting time. -/
theorem eventually_sourceTimeInterval_scale_small (hh : 0 < h) (hδ : 0 < δ) :
    ∀ᶠ a in atTop, 2 * δ * sourceScheduleScale h δ a ≤ Real.log 2 := by
  have hc : 0 < 2 * δ * h := by positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B := -Real.log (Real.log 2 / (2 * δ * h)) / δ
  filter_upwards [eventually_ge_atTop B] with a ha
  have harg : -δ * a ≤ Real.log (Real.log 2 / (2 * δ * h)) := by
    have hm := (div_le_iff₀ hδ).mp ha
    linarith only [hm]
  have he := Real.exp_le_exp_of_le harg
  rw [Real.exp_log (div_pos hl hc)] at he
  calc
    _ = Real.exp (-δ * a) * (2 * δ * h) := by unfold sourceScheduleScale; ring
    _ ≤ _ := (le_div_iff₀ hc).mp he

/-- For all sufficiently late starts, the scale ratio bounds hold on every
source time interval. -/
theorem eventually_sourceTimeInterval_scale_ratio (hh : 0 < h) (hδ : 0 < δ) :
    ∀ᶠ a in atTop, ∀ m t, t ∈ sourceTimeInterval h δ a m →
      1 ≤ sourceScheduleScale h δ (sourceTimeNode h δ a m) / sourceScheduleScale h δ t ∧
        sourceScheduleScale h δ (sourceTimeNode h δ a m) / sourceScheduleScale h δ t ≤ 2 :=
  (eventually_sourceTimeInterval_scale_small hh hδ).mono fun _ ha _ _ ht ↦
    sourceTimeInterval_scale_ratio hh hδ.le ha ht

/-- The constant lower frequency scale for a dyadic shell on one time interval. -/
@[expose] noncomputable def sourceCellFrequency (h δ a : ℝ) (m k : ℕ) : ℝ :=
  2 ^ k + (sourceScheduleScale h δ (sourceTimeNode h δ a m))⁻¹

/-- The number of equal cells is the floor of the interval length times its
constant frequency scale. -/
@[expose] noncomputable def sourceCellCount (h δ a : ℝ) (m k : ℕ) : ℕ :=
  ⌊(2 * sourceScheduleScale h δ (sourceTimeNode h δ a m)) *
      sourceCellFrequency h δ a m k⌋₊

/-- The common length of the cells for a time interval and frequency shell. -/
@[expose] noncomputable def sourceCellLength (h δ a : ℝ) (m k : ℕ) : ℝ :=
  (2 * sourceScheduleScale h δ (sourceTimeNode h δ a m)) / sourceCellCount h δ a m k

/-- The endpoints of the equal subdivision, starting at the left node. -/
@[expose] noncomputable def sourceCellNode (h δ a : ℝ) (m k j : ℕ) : ℝ :=
  sourceTimeNode h δ a m + j * sourceCellLength h δ a m k

/-- One half-open time cell of the equal subdivision for a fixed shell. -/
@[expose] noncomputable def sourceTimeCell (h δ a : ℝ) (m k : ℕ)
    (j : Fin (sourceCellCount h δ a m k)) : Set ℝ :=
  Ioc (sourceCellNode h δ a m k j) (sourceCellNode h δ a m k (j.val + 1))

private theorem sourceCellFrequency_pos (hh : 0 < h) (m k : ℕ) :
    0 < sourceCellFrequency h δ a m k :=
  add_pos (by positivity) (inv_pos.mpr (scale_pos hh _))

private theorem two_le_sourceCellFrequency_mul (hh : 0 < h) (m k : ℕ) :
    2 ≤ (2 * sourceScheduleScale h δ (sourceTimeNode h δ a m)) *
      sourceCellFrequency h δ a m k := by
  let H := sourceScheduleScale h δ (sourceTimeNode h δ a m)
  have hH : 0 < H := scale_pos hh _
  change 2 ≤ (2 * H) * (2 ^ k + H⁻¹)
  rw [mul_add, mul_assoc 2 H H⁻¹, mul_inv_cancel₀ hH.ne', mul_one]
  exact le_add_of_nonneg_left (by positivity)

/-- Each time interval has at least two cells on every shell. -/
theorem two_le_sourceCellCount (hh : 0 < h) (m k : ℕ) :
    2 ≤ sourceCellCount h δ a m k := by
  unfold sourceCellCount
  apply Nat.le_floor
  simpa only [Nat.cast_ofNat] using two_le_sourceCellFrequency_mul (a := a) hh m k

private theorem sourceCellCount_cast_pos (hh : 0 < h) (m k : ℕ) :
    0 < (sourceCellCount h δ a m k : ℝ) :=
  Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (two_le_sourceCellCount hh m k))

/-- The frozen shell frequency scale is within a factor of two of the sum of
the actual frequency and the inverse left endpoint scale. -/
theorem sourceCellFrequency_bounds (hh : 0 < h) (m : ℕ) {k : ℕ} {ω : ℝ}
    (hω : ω ∈ Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))) :
    sourceCellFrequency h δ a m k ≤ ω + (sourceScheduleScale h δ (sourceTimeNode h δ a m))⁻¹ ∧
      ω + (sourceScheduleScale h δ (sourceTimeNode h δ a m))⁻¹ ≤
        2 * sourceCellFrequency h δ a m k := by
  refine ⟨add_le_add_left hω.1 _, ?_⟩
  have hup := hω.2
  rw [pow_succ] at hup
  have hi := inv_nonneg.mpr (scale_pos (δ := δ) hh (sourceTimeNode h δ a m)).le
  unfold sourceCellFrequency
  linarith only [hup, hi]

/-- On shell `k`, each cell has length between the reciprocal of the constant
frequency scale and twice that reciprocal. -/
theorem sourceCellLength_bounds (hh : 0 < h) (m k : ℕ) :
    (sourceCellFrequency h δ a m k)⁻¹ ≤ sourceCellLength h δ a m k ∧
      sourceCellLength h δ a m k ≤ 2 * (sourceCellFrequency h δ a m k)⁻¹ := by
  let L := 2 * sourceScheduleScale h δ (sourceTimeNode h δ a m)
  let M := sourceCellFrequency h δ a m k
  let N := sourceCellCount h δ a m k
  change M⁻¹ ≤ L / (N : ℝ) ∧ L / (N : ℝ) ≤ 2 * M⁻¹
  have hM : 0 < M := sourceCellFrequency_pos hh _ _
  have hN : 0 < (N : ℝ) := sourceCellCount_cast_pos hh _ _
  have hx : 2 ≤ L * M := two_le_sourceCellFrequency_mul hh m k
  have hfloor : (N : ℝ) ≤ L * M := Nat.floor_le ((by norm_num : (0 : ℝ) ≤ 2).trans hx)
  have hfloor' : L * M < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  have hN₂ : 2 ≤ (N : ℝ) := by exact_mod_cast two_le_sourceCellCount (a := a) hh m k
  rw [← div_eq_mul_inv, ← one_div M]
  constructor
  · exact (div_le_div_iff₀ hM hN).mpr (by simpa only [one_mul] using hfloor)
  · exact (div_le_div_iff₀ hN hM).mpr (by linarith only [hfloor', hN₂])

/-- Consecutive subdivision nodes differ by the common cell length. -/
theorem sourceCellNode_succ_sub (h δ a : ℝ) (m k j : ℕ) :
    sourceCellNode h δ a m k (j + 1) - sourceCellNode h δ a m k j =
      sourceCellLength h δ a m k := by
  unfold sourceCellNode
  rw [Nat.cast_succ]
  ring

/-- The first subdivision node equals the left endpoint. -/
@[simp] theorem sourceCellNode_zero (h δ a : ℝ) (m k : ℕ) :
    sourceCellNode h δ a m k 0 = sourceTimeNode h δ a m := by
  simp only [sourceCellNode, Nat.cast_zero, zero_mul, add_zero]

/-- The final subdivision node equals the right endpoint. -/
theorem sourceCellNode_count (hh : 0 < h) (m k : ℕ) :
    sourceCellNode h δ a m k (sourceCellCount h δ a m k) = sourceTimeNode h δ a (m + 1) := by
  rw [sourceCellNode, sourceCellLength, mul_div_cancel₀ _ (sourceCellCount_cast_pos hh m k).ne',
    sourceTimeNode_succ]

private theorem monotone_sourceCellNode (hh : 0 < h) (m k : ℕ) :
    Monotone (sourceCellNode h δ a m k) := by
  have hlen := (inv_pos.mpr (sourceCellFrequency_pos (a := a) (δ := δ) hh m k)).le.trans
    (sourceCellLength_bounds (a := a) (δ := δ) hh m k).1
  intro i j hij
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hlen) _

/-- The subdivision is an exact cover of the parent time interval. -/
theorem iUnion_sourceTimeCell (hh : 0 < h) (m k : ℕ) :
    ⋃ j, sourceTimeCell h δ a m k j = sourceTimeInterval h δ a m := by
  have h := (monotone_sourceCellNode (a := a) (δ := δ) hh m k).biUnion_Ico_Ioc_map_succ
    0 (sourceCellCount h δ a m k)
  rw [sourceCellNode_zero, sourceCellNode_count hh] at h
  change (⋃ j ∈ Ico 0 (sourceCellCount _ _ _ _ _),
    Ioc (sourceCellNode _ _ _ _ _ j) (sourceCellNode _ _ _ _ _ (j + 1))) =
      sourceTimeInterval _ _ _ _ at h
  refine le_antisymm (iUnion_subset fun j ↦ ?_) fun t ht ↦ ?_
  · rw [← h]
    intro t ht
    exact mem_iUnion₂.mpr ⟨(j : ℕ), ⟨Nat.zero_le _, j.isLt⟩, ht⟩
  · rw [← h] at ht
    obtain ⟨j, hj, ht⟩ := mem_iUnion₂.mp ht
    exact mem_iUnion.mpr ⟨⟨j, hj.2⟩, ht⟩

/-- Distinct cells within a time interval on a fixed shell are disjoint. -/
theorem pairwiseDisjoint_sourceTimeCell (hh : 0 < h) (m k : ℕ) :
    Pairwise (Disjoint on sourceTimeCell h δ a m k) := by
  intro i j hij
  exact (monotone_sourceCellNode hh m k).pairwise_disjoint_on_Ioc_succ
    (show (i : ℕ) ≠ (j : ℕ) from fun he ↦ hij (Fin.ext he))

/-- Every subdivision cell is Borel measurable. -/
theorem measurableSet_sourceTimeCell (h δ a : ℝ) (m k : ℕ)
    (j : Fin (sourceCellCount h δ a m k)) :
    MeasurableSet (sourceTimeCell h δ a m k j) := measurableSet_Ioc

/-- The shell with frequencies at least `2 ^ k` and strictly below `2 ^ (k + 1)`. -/
@[expose] def sourceDyadicShell {X : Type*} (frequency : X → ℝ) (k : ℕ) : Set X :=
  frequency ⁻¹' Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))

/-- The sharp frequency shells are measurable for a measurable frequency map. -/
theorem measurableSet_sourceDyadicShell {X : Type*} [MeasurableSpace X]
    {frequency : X → ℝ} (hf : Measurable frequency) (k : ℕ) :
    MeasurableSet (sourceDyadicShell frequency k) :=
  hf measurableSet_Ico

/-- Distinct frequency shells are disjoint. -/
theorem pairwiseDisjoint_sourceDyadicShell {X : Type*} (frequency : X → ℝ) :
    Pairwise (Disjoint on sourceDyadicShell frequency) := by
  intro i j hij
  have hp := (pow_right_strictMono₀ (by norm_num : 1 < (2 : ℝ))).monotone
  exact (hp.pairwise_disjoint_on_Ico_succ hij).preimage frequency

/-- The shell union is exactly the set of frequencies at least one. -/
theorem iUnion_sourceDyadicShell {X : Type*} (frequency : X → ℝ) :
    ⋃ k, sourceDyadicShell frequency k = frequency ⁻¹' Ici 1 := by
  have hp := pow_right_strictMono₀ (by norm_num : 1 < (2 : ℝ))
  have hbound : ¬ BddAbove (range (fun k : ℕ ↦ (2 : ℝ) ^ k)) := by
    rintro ⟨B, hB⟩
    obtain ⟨k, hk⟩ := exists_nat_gt B
    have hkpow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast k.lt_two_pow_self
    exact (hk.trans hkpow).not_ge (hB (mem_range_self k))
  have hcover := iUnion_Ico_map_succ_eq_Ici
    (fun k : ℕ ↦ hp.monotone (bot_le : ⊥ ≤ k)) hbound
  change (⋃ k : ℕ, Ico ((2 : ℝ) ^ k) (2 ^ (k + 1))) = Ici ((2 : ℝ) ^ 0) at hcover
  simp only [pow_zero] at hcover
  simp only [sourceDyadicShell, ← preimage_iUnion, hcover]

/-- The cells cut the entire open time tail on each fixed frequency shell. -/
theorem iUnion_sourceTimeCell_prod_shell {X : Type*} (frequency : X → ℝ)
    (hh : 0 < h) (hδ : 0 ≤ δ) (k : ℕ) :
    (⋃ i : Σ m : ℕ, Fin (sourceCellCount h δ a m k),
      sourceTimeCell h δ a i.1 k i.2 ×ˢ sourceDyadicShell frequency k) =
        Ioi a ×ˢ sourceDyadicShell frequency k := by
  rw [iUnion_sigma]
  change (⋃ m, ⋃ j : Fin (sourceCellCount h δ a m k),
    sourceTimeCell h δ a m k j ×ˢ sourceDyadicShell frequency k) = _
  simp_rw [← iUnion_prod_const, iUnion_sourceTimeCell hh, iUnion_sourceTimeInterval hh hδ]

/-- On a fixed shell, the cells are disjoint across both interval and subdivision indices. -/
theorem pairwiseDisjoint_sourceTimeCell_prod_shell {X : Type*} (frequency : X → ℝ)
    (hh : 0 < h) (k : ℕ) :
    Pairwise (Disjoint on (fun i : Σ m : ℕ, Fin (sourceCellCount h δ a m k) ↦
      sourceTimeCell h δ a i.1 k i.2 ×ˢ sourceDyadicShell frequency k)) := by
  rintro ⟨m, i⟩ ⟨n, j⟩ hij
  apply Disjoint.set_prod_left
  by_cases hmn : m = n
  · subst n
    exact pairwiseDisjoint_sourceTimeCell hh m k (fun he ↦ hij (congrArg (Sigma.mk m) he))
  · have his : sourceTimeCell h δ a m k i ⊆ sourceTimeInterval h δ a m := by
      rw [← iUnion_sourceTimeCell hh m k]
      exact subset_iUnion _ i
    have hjs : sourceTimeCell h δ a n k j ⊆ sourceTimeInterval h δ a n := by
      rw [← iUnion_sourceTimeCell hh n k]
      exact subset_iUnion _ j
    exact (pairwiseDisjoint_sourceTimeInterval hh hmn).mono his hjs

/-- The shellwise rectangles cover the open time tail at all frequencies at least one. -/
theorem iUnion_sourceTimeCell_prod_dyadicShell {X : Type*} (frequency : X → ℝ)
    (hh : 0 < h) (hδ : 0 ≤ δ) :
    (⋃ k, ⋃ i : Σ m : ℕ, Fin (sourceCellCount h δ a m k),
      sourceTimeCell h δ a i.1 k i.2 ×ˢ sourceDyadicShell frequency k) =
        Ioi a ×ˢ (frequency ⁻¹' Ici 1) := by
  simp_rw [iUnion_sourceTimeCell_prod_shell frequency hh hδ, ← prod_iUnion,
    iUnion_sourceDyadicShell]

/-- The rectangles are pairwise disjoint across all shell, interval and subdivision indices. -/
theorem pairwiseDisjoint_sourceTimeCell_prod_dyadicShell {X : Type*} (frequency : X → ℝ)
    (hh : 0 < h) :
    Pairwise (Disjoint on
      (fun i : Σ k : ℕ, Σ m : ℕ, Fin (sourceCellCount h δ a m k) ↦
        sourceTimeCell h δ a i.2.1 i.1 i.2.2 ×ˢ sourceDyadicShell frequency i.1)) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ hij
  by_cases hkl : k = l
  · subst l
    exact pairwiseDisjoint_sourceTimeCell_prod_shell frequency hh k
      (fun he ↦ hij (congrArg (Sigma.mk k) he))
  · exact (pairwiseDisjoint_sourceDyadicShell frequency hkl).set_prod_right _ _

/-- Each time and frequency rectangle is measurable. -/
theorem measurableSet_sourceTimeCell_prod_shell {X : Type*} [MeasurableSpace X]
    {frequency : X → ℝ} (hf : Measurable frequency) (h δ a : ℝ) (m k : ℕ)
    (j : Fin (sourceCellCount h δ a m k)) :
    MeasurableSet (sourceTimeCell h δ a m k j ×ˢ sourceDyadicShell frequency k) :=
  (measurableSet_sourceTimeCell h δ a m k j).prod (measurableSet_sourceDyadicShell hf k)

end NLW
