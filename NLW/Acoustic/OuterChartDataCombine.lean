module

public import NLW.Acoustic.OuterChartDataMatchError

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One trace for both adjustments, with bounds uniform in `R₀`

Section 4.3. The coefficients of the second free trace are bounded in terms of `R₀`, while the first
ones have bounds which do not involve `R₀`. In the potential the second trace carries an additional
factor `ε`. The two traces are combined to one with coefficients `c₁ + ε c₂`. For each `R₀` let `ε`
be at most a number depending on `R₀`. A suitable choice of these numbers gives bounds for the
combined coefficients, in every order, which are uniform in `R₀`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- For countably many sequences of constants there are positive numbers `e R` such
that each sequence multiplied by `t ≤ e R` is bounded. -/
theorem exists_outerChartDiagonal (B : ℕ → ℕ → ℕ → ℝ) (hB : ∀ R j d, 0 ≤ B R j d) :
    ∃ e : ℕ → ℝ, (∀ R, 0 < e R ∧ e R ≤ 1) ∧ ∀ j d, ∃ S, 0 ≤ S ∧ ∀ R t, 0 ≤ t → t ≤ e R →
      t * B R j d ≤ S := by
  let b : ℕ → ℝ := fun R ↦ ∑ j ∈ Finset.range (R + 1), ∑ d ∈ Finset.range (R + 1), B R j d
  have hb (R : ℕ) : 0 ≤ b R :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun d _ ↦ hB R j d
  have hle {R j d : ℕ} (hj : j ≤ R) (hd : d ≤ R) : B R j d ≤ b R := by
    refine (Finset.single_le_sum (f := fun d ↦ B R j d) (fun d _ ↦ hB R j d)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hd))).trans ?_
    exact Finset.single_le_sum (f := fun j ↦ ∑ d ∈ Finset.range (R + 1), B R j d)
      (fun j _ ↦ Finset.sum_nonneg fun d _ ↦ hB R j d) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  refine ⟨fun R ↦ (1 + b R)⁻¹, fun R ↦ ⟨by have := hb R; positivity,
    inv_le_one_of_one_le₀ (by linarith [hb R])⟩, fun j d ↦
      ⟨1 + ∑ R ∈ Finset.range (j + d + 1), B R j d,
        add_nonneg zero_le_one (Finset.sum_nonneg fun R _ ↦ hB R j d), fun R t ht hte ↦ ?_⟩⟩
  have h₀ : 0 ≤ ∑ R ∈ Finset.range (j + d + 1), B R j d := Finset.sum_nonneg fun R _ ↦ hB R j d
  have h₁ : t ≤ 1 := hte.trans (inv_le_one_of_one_le₀ (by linarith [hb R]))
  rcases le_or_gt (j + d) R with h | h
  · have h₂ : t * B R j d ≤ (1 + b R)⁻¹ * (1 + b R) := by
      refine mul_le_mul hte ((hle (by omega) (by omega)).trans (by linarith)) (hB R j d) ?_
      have := hb R
      positivity
    rw [inv_mul_cancel₀ (by linarith [hb R])] at h₂
    linarith
  · have h₂ : B R j d ≤ ∑ R ∈ Finset.range (j + d + 1), B R j d :=
      Finset.single_le_sum (f := fun R ↦ B R j d) (fun R _ ↦ hB R j d)
        (Finset.mem_range.mpr (by omega))
    have h₃ : t * B R j d ≤ 1 * B R j d := mul_le_mul_of_nonneg_right h₁ (hB R j d)
    linarith

/-- The combined coefficients of two free traces. -/
@[expose] noncomputable def outerChartCombined (e : ℝ) (c c' : (ℝ × ℝ) → OutgoingLabel → ℂ)
    (y : ℝ × ℝ) (m : OutgoingLabel) : ℂ := c y m + (e : ℂ) * c' y m

variable {P : Type*} {ε : P → ℝ} {c c' : P → (ℝ × ℝ) → OutgoingLabel → ℂ}

private theorem coeff_summable (h : OuterChartTraces c) (i : P) (y : ℝ × ℝ) :
    Summable fun m ↦ ‖c i y m‖ := by
  obtain ⟨M, hM, _, hb⟩ := h.moments
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) (hM 0 0)
  have h₁ := hb i 0 0 m y
  rwa [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h₁

/-- The combined trace is the sum of the first trace and `ε` times the second. -/
theorem outerChartTrace_combined (h : OuterChartTraces c) (h' : OuterChartTraces c') (J Λ : ℕ)
    (i : P) (x : OutgoingJetPoint) :
    outerChartTrace J Λ (ε i) (outerChartCombined (ε i) (c i) (c' i)) x =
      outerChartTrace J Λ (ε i) (c i) x + ε i * outerChartTrace J Λ (ε i) (c' i) x := by
  have hs {c : P → (ℝ × ℝ) → OutgoingLabel → ℂ} (h : OuterChartTraces c) :
      Summable fun m ↦ outgoingTraceMode J Λ m (ε i) (1 + ε i * x.1) x.2.2 * c i x.2.1 m :=
    Summable.of_norm_bounded (coeff_summable h i x.2.1) fun m ↦ by simp
  have h₁ : outgoingTraceSeries J Λ (ε i) (1 + ε i * x.1) x.2.2
      (outerChartCombined (ε i) (c i) (c' i) x.2.1) =
      outgoingTraceSeries J Λ (ε i) (1 + ε i * x.1) x.2.2 (c i x.2.1) +
        (ε i : ℂ) * outgoingTraceSeries J Λ (ε i) (1 + ε i * x.1) x.2.2 (c' i x.2.1) := by
    unfold outgoingTraceSeries
    rw [← tsum_mul_left, ← (hs h).tsum_add ((hs h').mul_left _)]
    refine tsum_congr fun m ↦ ?_
    unfold outerChartCombined
    ring
  unfold outerChartTrace
  rw [h₁, Complex.add_re, Complex.re_ofReal_mul]

/-- The combined coefficients satisfy the bounds for traces, uniformly over a family
in which the second coefficients multiplied by `ε` are bounded in every order. -/
theorem outerChartCombined_traces (h : OuterChartTraces c)
    (hs : ∀ i m, ContDiff ℝ ∞ fun y ↦ c' i y m)
    (hb : ∀ j d, ∃ S, 0 ≤ S ∧ ∀ i m y, |ε i| * ((1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z ↦ c' i z m) y‖) ≤ S * outerChartLabelWeight m) :
    OuterChartTraces fun i ↦ outerChartCombined (ε i) (c i) (c' i) := by
  obtain ⟨M, hM, hM₀, hMb⟩ := h.moments
  choose S hS hSb using hb
  refine ⟨fun i m ↦ (h.smooth i m).add (contDiff_const.mul (hs i m)),
    fun j d m ↦ M j d m + S j d * outerChartLabelWeight m,
    fun j d ↦ (hM j d).add (summable_outerChartLabelWeight.mul_left _),
    fun j d m ↦ add_nonneg (hM₀ j d m) (mul_nonneg (hS j d) (outerChartLabelWeight_nonneg m)),
    fun i j d m y ↦ ?_⟩
  have h₁ := iteratedFDeriv_const_smul_apply' (i := j) (a := (ε i : ℂ)) (x := y)
    ((hs i m).contDiffAt.of_le (show (j : ℕ∞ω) ≤ ∞ by simp))
  have h₂ := fun_iteratedFDeriv_add_apply (i := j) (x := y)
    ((h.smooth i m).contDiffAt.of_le (show (j : ℕ∞ω) ≤ ∞ by simp))
    (((hs i m).const_smul (ε i : ℂ)).contDiffAt.of_le (show (j : ℕ∞ω) ≤ ∞ by simp))
  have hq : 0 ≤ (1 + quadHeight m.val) ^ d := by unfold quadHeight; positivity
  change (1 + quadHeight m.val) ^ d *
    ‖iteratedFDeriv ℝ j (fun z ↦ c i z m + (ε i : ℂ) • c' i z m) y‖ ≤ _
  rw [h₂, h₁]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hq).trans ?_
  rw [mul_add, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine add_le_add (hMb i j d m y) ((le_of_eq ?_).trans (hSb j d i m y))
  ring

end NLW
