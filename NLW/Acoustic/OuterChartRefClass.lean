module

public import NLW.Acoustic.OuterSlowWeight
import all NLW.Acoustic.OuterSlowWeight
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.ShiftedProjectedWordEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions with small weighted words of positive order

Section 6.3, (6.9), on the angular charts. A function on the slab belongs to the class at a point if
it is bounded there and its weighted words of positive order are at most a small factor `η` times
the same constant. The class is closed under sums, products and reciprocals.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- The class of functions at a point `q` of the slab: smooth near `q`, bounded by `C` there, with
weighted words of positive order through `M` at most `C η`. -/
structure OuterChartRefTame (J lam tau η : ℝ) (M : ℕ) (C : ℝ) (f : ℝ × E → ℝ) (q : ℝ × E) : Prop where
  smooth : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ f z
  value : |f q| ≤ C
  word : ∀ w : List MixedLetter, 0 < w.length → w.length ≤ M →
    ω lam tau w * |dampingAmbientWord J f w q| ≤ C * η

namespace OuterChartRefTame

variable {J lam tau η C D : ℝ} {M : ℕ} {f g : ℝ × E → ℝ} {q : ℝ × E}

theorem nonneg (h : OuterChartRefTame J lam tau η M C f q) : 0 ≤ C := (abs_nonneg _).trans h.value

theorem mono (h : OuterChartRefTame J lam tau η M C f q) (hη : 0 ≤ η) (hC : C ≤ D) :
    OuterChartRefTame J lam tau η M D f q :=
  ⟨h.smooth, h.value.trans hC, fun w hw₀ hw ↦ (h.word w hw₀ hw).trans (mul_le_mul_of_nonneg_right hC hη)⟩

/-- All words are bounded by the constant. -/
theorem all (h : OuterChartRefTame J lam tau η M C f q) (hη₁ : η ≤ 1) (w : List MixedLetter)
    (hw : w.length ≤ M) : ω lam tau w * |dampingAmbientWord J f w q| ≤ C := by
  rcases Nat.eq_zero_or_pos w.length with h₀ | h₀
  · obtain rfl := List.length_eq_zero_iff.mp h₀
    change 1 * |f q| ≤ C
    rw [one_mul]
    exact h.value
  · exact (h.word w h₀ hw).trans (mul_le_of_le_one_right h.nonneg hη₁)

theorem congr (h : OuterChartRefTame J lam tau η M C f q) (he : g =ᶠ[𝓝 q] f) :
    OuterChartRefTame J lam tau η M C g q := by
  refine ⟨?_, ?_, fun w hw₀ hw ↦ ?_⟩
  · filter_upwards [h.smooth, he.eventuallyEq_nhds] with z hz hz'
    exact hz.congr_of_eventuallyEq hz'
  · rw [he.eq_of_nhds]
    exact h.value
  · rw [(outerExactWord_congr he w).eq_of_nhds]
    exact h.word w hw₀ hw

theorem const (hη : 0 ≤ η) (c : ℝ) : OuterChartRefTame J lam tau η M |c| (fun _ ↦ c) q := by
  refine ⟨Eventually.of_forall fun _ ↦ contDiffAt_const, le_rfl, fun w hw₀ _ ↦ ?_⟩
  have h := outerSlowWord_affine (J := J) (A := fun _ ↦ (0 : ℝ)) (q := q)
    (Eventually.of_forall fun _ ↦ contDiffAt_const) c (0 : ℝ) w
  have h₁ : dampingAmbientWord J (fun _ ↦ c) w q = 0 := by
    simpa [List.ne_nil_of_length_pos hw₀] using h
  rw [h₁, abs_zero, mul_zero]
  exact mul_nonneg (abs_nonneg c) hη

theorem add (hf : OuterChartRefTame J lam tau η M C f q) (hg : OuterChartRefTame J lam tau η M D g q)
    (hl : 0 < lam) (ht : 0 < tau) : OuterChartRefTame J lam tau η M (C + D) (fun z ↦ f z + g z) q := by
  have h₀ := hf.smooth.and hg.smooth
  refine ⟨h₀.mono fun z hz ↦ hz.1.add hz.2, (abs_add_le _ _).trans (add_le_add hf.value hg.value),
    fun w hw₀ hw ↦ ?_⟩
  rw [outerSlowWord_add h₀]
  have h₁ := mul_le_mul_of_nonneg_left (abs_add_le (dampingAmbientWord J f w q)
    (dampingAmbientWord J g w q)) (mixedWordWeight_pos hl ht w).le
  rw [mul_add] at h₁
  rw [add_mul]
  exact h₁.trans (add_le_add (hf.word w hw₀ hw) (hg.word w hw₀ hw))

theorem mul (hf : OuterChartRefTame J lam tau η M C f q) (hg : OuterChartRefTame J lam tau η M D g q)
    (hl : 0 < lam) (ht : 0 < tau) (hη : 0 ≤ η) (hη₁ : η ≤ 1) :
    OuterChartRefTame J lam tau η M (2 ^ M * (C * D)) (fun z ↦ f z * g z) q := by
  have h₀ := hf.smooth.and hg.smooth
  have hC := hf.nonneg
  have hD := hg.nonneg
  refine ⟨h₀.mono fun z hz ↦ hz.1.mul hz.2, ?_, fun w hw₀ hw ↦ ?_⟩
  · rw [abs_mul]
    exact (mul_le_mul hf.value hg.value (abs_nonneg _) hC).trans
      (le_mul_of_one_le_left (mul_nonneg hC hD) (one_le_pow₀ one_le_two))
  · have hω := mixedWordWeight_pos hl ht w
    rw [outerSlowWord_mul h₀, ← abs_of_pos hω, ← abs_mul, ← List.sum_map_mul_left,
      ← Real.norm_eq_abs]
    refine (outerExact_norm_sum_le _ _ (K := C * D * η) fun p hp ↦ ?_).trans ?_
    · have h := graphWordSplits_length hp
      have k₁ := mul_nonneg (mixedWordWeight_pos hl ht p.1).le
        (abs_nonneg (dampingAmbientWord J f p.1 q))
      have k₂ := mul_nonneg (mixedWordWeight_pos hl ht p.2).le
        (abs_nonneg (dampingAmbientWord J g p.2 q))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hω, ← mixedWordWeight_splits lam tau hp, abs_mul,
        mul_mul_mul_comm]
      rcases Nat.eq_zero_or_pos p.1.length with h₁ | h₁
      · refine (mul_le_mul (hf.all hη₁ p.1 (by omega)) (hg.word p.2 (by omega) (by omega)) k₂ hC).trans_eq ?_
        ring
      · refine (mul_le_mul (hf.word p.1 h₁ (by omega)) (hg.all hη₁ p.2 (by omega)) k₂
          (mul_nonneg hC hη)).trans_eq ?_
        ring
    · rw [outerExact_splits_card]
      push_cast
      have h₁ : (2 : ℝ) ^ w.length ≤ 2 ^ M := pow_le_pow_right₀ one_le_two hw
      have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg (mul_nonneg hC hD) hη)
      linarith only [h₂]

theorem const_mul (hf : OuterChartRefTame J lam tau η M C f q) (c : ℝ) :
    OuterChartRefTame J lam tau η M (|c| * C) (fun z ↦ c * f z) q := by
  refine ⟨hf.smooth.mono fun z hz ↦ contDiffAt_const.mul hz, ?_, fun w hw₀ hw ↦ ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hf.value (abs_nonneg _)
  · have h := outerSlowWord_affine (J := J) hf.smooth (0 : ℝ) c w
    have h₁ : dampingAmbientWord J (fun z ↦ c * f z) w q = c * dampingAmbientWord J f w q := by
      have e : (fun z ↦ c * f z) = fun z ↦ (0 : ℝ) + f z • c := funext fun z ↦ by
        rw [zero_add, smul_eq_mul, mul_comm]
      rw [e, h, ite_self, zero_add, smul_eq_mul, mul_comm]
    rw [h₁, abs_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.word w hw₀ hw) (abs_nonneg _)

theorem neg (hf : OuterChartRefTame J lam tau η M C f q) :
    OuterChartRefTame J lam tau η M C (fun z ↦ -f z) q := by
  have h := hf.const_mul (-1)
  rw [abs_neg, abs_one, one_mul] at h
  exact h.congr (Eventually.of_forall fun _ ↦ (neg_one_mul _).symm)

theorem sub (hf : OuterChartRefTame J lam tau η M C f q) (hg : OuterChartRefTame J lam tau η M D g q)
    (hl : 0 < lam) (ht : 0 < tau) : OuterChartRefTame J lam tau η M (C + D) (fun z ↦ f z - g z) q :=
  (hf.add hg.neg hl ht).congr (Eventually.of_forall fun _ ↦ sub_eq_add_neg _ _)

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℝ × E → ℝ} (hη : 0 ≤ η) (hl : 0 < lam) (ht : 0 < tau)
    (hF : ∀ i ∈ s, OuterChartRefTame J lam tau η M C (F i) q) :
    OuterChartRefTame J lam tau η M (s.card * C) (fun z ↦ ∑ i ∈ s, F i z) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := const (J := J) (lam := lam) (tau := tau) (M := M) (q := q) hη 0
    rw [abs_zero] at h
    simpa using h
  | insert i s hi ih =>
    have h := (hF i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj)) hl ht
    refine (h.mono hη (le_of_eq ?_)).congr (Eventually.of_forall fun _ ↦ Finset.sum_insert hi)
    rw [Finset.card_insert_of_notMem hi]
    push_cast
    ring

end OuterChartRefTame

private noncomputable def refInverse (C : ℝ) : ℕ → ℝ
  | 0 => 2
  | n + 1 => refInverse C n + 2 * (2 ^ (n + 1) * (C * refInverse C n))

private theorem refInverse_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ refInverse C n := by
  induction n with
  | zero => norm_num [refInverse]
  | succ n ih =>
    rw [refInverse]
    positivity

/-- The class is closed under reciprocals of functions of absolute value at least `1 / 2`. -/
theorem exists_outerChartRefTame_inv (M : ℕ) (C : ℝ) : ∃ K ≥ (0 : ℝ), ∀ {J lam tau η : ℝ}
    {f : ℝ × E → ℝ} {q : ℝ × E}, 0 < lam → 0 < tau → 0 ≤ η → η ≤ 1 →
    OuterChartRefTame J lam tau η M C f q → 1 / 2 ≤ |f q| →
    OuterChartRefTame J lam tau η M K (fun z ↦ (f z)⁻¹) q := by
  refine ⟨refInverse (max C 0) M, refInverse_nonneg (le_max_right _ _) M, ?_⟩
  intro J lam tau η f q hl ht hη hη₁ h hq
  have hC : 0 ≤ C := h.nonneg
  rw [max_eq_left hC]
  have hω (w : List MixedLetter) : 0 < ω lam tau w := mixedWordWeight_pos hl ht w
  have hq₀ : 0 < |f q| := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hq
  have hne : ∀ᶠ z in 𝓝 q, f z ≠ 0 :=
    h.smooth.self_of_nhds.continuousAt.eventually_ne (abs_pos.mp hq₀)
  let V := fun w ↦ ω lam tau w * |dampingAmbientWord J (fun z ↦ (f z)⁻¹) w q|
  suffices hs : ∀ n, ∀ w : List MixedLetter, w.length ≤ n → w.length ≤ M →
      V w ≤ refInverse C n ∧ (0 < w.length → V w ≤ refInverse C n * η) by
    have hinv : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ (fun z ↦ (f z)⁻¹) z :=
      (h.smooth.and hne).mono fun z hz ↦ hz.1.inv hz.2
    refine ⟨hinv, ?_, fun w hw₀ hw ↦ (hs M w hw hw).2 hw₀⟩
    have h₁ := (hs M [] (Nat.zero_le _) (Nat.zero_le _)).1
    change 1 * |(f q)⁻¹| ≤ _ at h₁
    rwa [one_mul] at h₁
  intro n
  induction n with
  | zero =>
    intro w hw _
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    refine ⟨?_, fun h ↦ absurd h (lt_irrefl _)⟩
    change 1 * |(f q)⁻¹| ≤ 2
    rw [one_mul, abs_inv, inv_le_comm₀ hq₀ zero_lt_two]
    simpa using hq
  | succ n ih =>
    intro w hw hwM
    have hc := refInverse_nonneg hC n
    have hcc : refInverse C n ≤ refInverse C (n + 1) := by
      rw [refInverse]
      exact le_add_of_nonneg_right (by positivity)
    by_cases hwn : w.length ≤ n
    · obtain ⟨h₁, h₂⟩ := ih w hwn hwM
      exact ⟨h₁.trans hcc, fun h₀ ↦ (h₂ h₀).trans (mul_le_mul_of_nonneg_right hcc hη)⟩
    · have hlen : w.length = n + 1 := by omega
      have hw₀ : 0 < w.length := by omega
      have hprod := outerSlowWord_mul (J := J) (u := f) (v := fun z ↦ (f z)⁻¹) (q := q)
        ((h.smooth.and hne).mono fun z hz ↦ ⟨hz.1, hz.1.inv hz.2⟩) w
      have hone : (fun z ↦ f z * (f z)⁻¹) =ᶠ[𝓝 q] fun _ ↦ 1 := hne.mono fun z hz ↦ mul_inv_cancel₀ hz
      rw [(outerExactWord_congr hone w).eq_of_nhds, word_one (List.ne_nil_of_length_pos hw₀),
        splits_sum] at hprod
      set T := ((graphWordCoefficientSplits w).map fun p ↦ dampingAmbientWord J f p.1 q *
        dampingAmbientWord J (fun z ↦ (f z)⁻¹) p.2 q).sum with hT
      change 0 = f q * dampingAmbientWord J (fun z ↦ (f z)⁻¹) w q + T at hprod
      have hTle : ω lam tau w * |T| ≤ 2 ^ (n + 1) * (C * refInverse C n) * η := by
        rw [← abs_of_pos (hω w), ← abs_mul, hT, ← List.sum_map_mul_left, ← Real.norm_eq_abs]
        refine (outerExact_norm_sum_le _ _ (K := C * η * refInverse C n) fun p hp ↦ ?_).trans ?_
        · have h₁ := graphWordCoefficientSplits_lengths hp
          have h₂ := graphWordSplits_length (mem_splits_of_mem_tail hp)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hω w),
            ← mixedWordWeight_splits lam tau (mem_splits_of_mem_tail hp), abs_mul,
            mul_mul_mul_comm]
          exact mul_le_mul (h.word p.1 (by omega) (by omega)) (ih p.2 (by omega) (by omega)).1
            (mul_nonneg (hω _).le (abs_nonneg _)) (mul_nonneg hC hη)
        · have h₁ := length_graphWordCoefficientSplits_le w
          rw [hlen] at h₁
          have h₂ : ((graphWordCoefficientSplits w).length : ℝ) ≤ 2 ^ (n + 1) := by exact_mod_cast h₁
          have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (mul_nonneg hC hη) hc)
          linarith only [h₃]
      have hmain : V w ≤ 2 * (2 ^ (n + 1) * (C * refInverse C n)) * η := by
        have h₁ : |dampingAmbientWord J (fun z ↦ (f z)⁻¹) w q| ≤ 2 * |T| := by
          have h₂ : |f q| * |dampingAmbientWord J (fun z ↦ (f z)⁻¹) w q| = |T| := by
            have h₃ : f q * dampingAmbientWord J (fun z ↦ (f z)⁻¹) w q = -T := by
              linarith only [hprod]
            rw [← abs_neg T, ← h₃, abs_mul]
          have := mul_le_mul_of_nonneg_right hq
            (abs_nonneg (dampingAmbientWord J (fun z ↦ (f z)⁻¹) w q))
          linarith only [this, h₂]
        calc V w ≤ ω lam tau w * (2 * |T|) := mul_le_mul_of_nonneg_left h₁ (hω w).le
          _ = 2 * (ω lam tau w * |T|) := by ring
          _ ≤ 2 * (2 ^ (n + 1) * (C * refInverse C n) * η) := by linarith only [hTle]
          _ = _ := by ring
      have h₂ : 2 * (2 ^ (n + 1) * (C * refInverse C n)) * η ≤ refInverse C (n + 1) * η := by
        refine mul_le_mul_of_nonneg_right ?_ hη
        rw [refInverse]
        exact le_add_of_nonneg_left hc
      exact ⟨(hmain.trans h₂).trans (mul_le_of_le_one_right (hc.trans hcc) hη₁), fun _ ↦ hmain.trans h₂⟩

end NLW
