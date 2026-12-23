module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith

/-! # Gap subsequences and transition delays

A sequence of gap centers tending to infinity supplies a geometrically separated
subsequence. Each transition can then be placed late enough to meet its own scale
bounds on the entire half-line starting at its left endpoint.
-/

public section

namespace NLW

open Filter

/-- A sequence tending to infinity has a positive, increasing subsequence with a
prescribed initial lower bound and a prescribed geometric separation factor. -/
theorem exists_geometrically_separated_subsequence {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (B q : ℝ) (hq : 1 ≤ q) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ StrictMono (c ∘ σ) ∧
      Tendsto (c ∘ σ) atTop atTop ∧ B < c (σ 0) ∧
      (∀ i, 0 < c (σ i)) ∧ ∀ i, q * c (σ i) < c (σ (i + 1)) := by
  obtain ⟨j, _, hj⟩ := exists_lt_of_tendsto_atTop hc 0 (max B 0)
  have hnext (k : ℕ) : ∃ m, k + 1 ≤ m ∧ max (q * c k) 0 < c m :=
    exists_lt_of_tendsto_atTop hc (k + 1) (max (q * c k) 0)
  choose next hindex hcenter using hnext
  let σ : ℕ → ℕ := Nat.rec j (fun _ k ↦ next k)
  have hσ : StrictMono σ :=
    strictMono_nat_of_lt_succ fun i ↦ hindex (σ i)
  have hpos (i : ℕ) : 0 < c (σ i) := by
    cases i with
    | zero => exact (le_max_right B 0).trans_lt hj
    | succ i => exact (le_max_right (q * c (σ i)) 0).trans_lt (hcenter (σ i))
  have hgap (i : ℕ) : q * c (σ i) < c (σ (i + 1)) :=
    (le_max_left (q * c (σ i)) 0).trans_lt (hcenter (σ i))
  refine ⟨σ, hσ, strictMono_nat_of_lt_succ ?_, hc.comp hσ.tendsto_atTop,
    (le_max_left B 0).trans_lt hj, hpos, hgap⟩
  intro i
  exact (le_mul_of_one_le_left (hpos i).le hq).trans_lt (hgap i)

/-- Positive delays can be chosen so that their transition intervals have gaps of
at least ten, with each left endpoint beyond its prescribed lower bound. The
delays and the left endpoints both tend to infinity. -/
theorem exists_separated_transition_delays (t b : ℕ → ℝ) (ht : ∀ i, 0 < t i) :
    ∃ A : ℕ → ℝ, (∀ i, 0 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      ∀ i, b i ≤ A i - Real.sqrt (A i) := by
  let late (x : ℝ) : ℝ := (max x 0 + 2) ^ 2
  have hlate_pos (x : ℝ) : 0 < late x :=
    sq_pos_of_pos (by linarith only [le_max_right x 0])
  have hlate_left (x : ℝ) : max x 0 ≤ late x - Real.sqrt (late x) := by
    change max x 0 ≤ (max x 0 + 2) ^ 2 - Real.sqrt ((max x 0 + 2) ^ 2)
    rw [Real.sqrt_sq (by linarith only [le_max_right x 0])]
    nlinarith only [sq_nonneg (max x 0), le_max_right x 0]
  let A : ℕ → ℝ := Nat.rec (late (b 0))
    (fun i prev ↦ late (max (b (i + 1)) (prev + t i + 10)))
  let left (i : ℕ) : ℝ := A i - Real.sqrt (A i)
  have hpos (i : ℕ) : 0 < A i := by
    cases i with
    | zero => exact hlate_pos _
    | succ i => exact hlate_pos _
  have hbase : 0 ≤ left 0 := (le_max_right (b 0) 0).trans (hlate_left _)
  have hgap (i : ℕ) : A i + t i + 10 ≤ left (i + 1) :=
    (le_max_right (b (i + 1)) (A i + t i + 10)).trans
      ((le_max_left _ 0).trans (hlate_left _))
  have hleft_le (i : ℕ) : left i ≤ A i := sub_le_self _ (Real.sqrt_nonneg _)
  have hgrow (i : ℕ) : left i + 1 ≤ left (i + 1) := by
    linarith only [hleft_le i, hgap i, ht i]
  have hnat (i : ℕ) : (i : ℝ) ≤ left i := by
    induction i with
    | zero => simpa only [Nat.cast_zero] using hbase
    | succ i ih =>
      rw [Nat.cast_succ]
      exact (add_le_add_left ih 1).trans (hgrow i)
  have hlim : Tendsto left atTop atTop :=
    tendsto_atTop_mono hnat tendsto_natCast_atTop_atTop
  refine ⟨A, hpos, strictMono_nat_of_lt_succ ?_, tendsto_atTop_mono hleft_le hlim,
    hlim, hgap, ?_⟩
  · intro i
    linarith only [hgap i, hleft_le (i + 1), ht i]
  · intro i
    cases i with
    | zero => exact (le_max_left (b 0) 0).trans (hlate_left _)
    | succ i =>
      exact (le_max_left (b (i + 1)) (A i + t i + 10)).trans
        ((le_max_left _ 0).trans (hlate_left _))

/-- For arbitrary positive transition lengths and smallness thresholds, the
delays can enforce both scale bounds at every time on or after the corresponding
left endpoint. The sequence of lower bounds allows further delays at each stage. -/
theorem exists_gap_transition_delays (K t threshold b : ℕ → ℝ) {h δ : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hthreshold : ∀ i, 0 < threshold i) :
    ∃ A : ℕ → ℝ, (∀ i, 0 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
      Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, b i ≤ A i - Real.sqrt (A i)) ∧
      ∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ^ 16 ≤ δ * a + Real.log (1 / h) ∧ h * Real.exp (-δ * a) < threshold i := by
  let bound (i : ℕ) : ℝ :=
    max (b i) (max ((K i ^ 16 - Real.log (1 / h)) / δ)
      ((Real.log h - Real.log (threshold i) + 1) / δ))
  obtain ⟨A, hpos, hmono, hlim, hleft, hgap, hbound⟩ :=
    exists_separated_transition_delays t bound ht
  refine ⟨A, hpos, hmono, hlim, hleft, hgap,
    fun i ↦ (le_max_left _ _).trans (hbound i), ?_⟩
  intro i a ha
  have hba : bound i ≤ a := (hbound i).trans ha
  have hscale : (K i ^ 16 - Real.log (1 / h)) / δ ≤ a :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hba)
  have hsmall : (Real.log h - Real.log (threshold i) + 1) / δ ≤ a :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hba)
  constructor
  · have hs := (div_le_iff₀ hδ).mp hscale
    linarith only [hs]
  · rw [← Real.exp_log hh, ← Real.exp_add, ← Real.exp_log (hthreshold i), Real.exp_lt_exp]
    have hs := (div_le_iff₀ hδ).mp hsmall
    linarith only [hs]

end NLW
