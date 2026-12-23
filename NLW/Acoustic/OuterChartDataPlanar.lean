module

public import NLW.Acoustic.OuterChartDataTransition
public import NLW.Acoustic.OuterChartDataCollar

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cutoffs on large chart disks

Section 3.3, the packets on the sphere: the charts are disks whose radii are at least a fixed
number. Cutoffs between concentric disks with fixed ratios of the radii have derivatives which are
bounded uniformly in the radius.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {P P' : Type*} {n : ℕ} {ε : P → ℝ} {Y : P → Set (ℝ × ℝ)}
  {Q₀ : P → InwardTraceParameters → ℝ} {c₀ : ℝ}

/-- The open disk of a given radius in the slow variables. -/
@[expose] def outerChartDisk (r : ℝ) : Set (ℝ × ℝ) := {y | y.1 ^ 2 + y.2 ^ 2 < r ^ 2}

theorem isOpen_outerChartDisk (r : ℝ) : IsOpen (outerChartDisk r) :=
  isOpen_lt (by fun_prop) continuous_const

theorem outerChartDisk_subset {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    outerChartDisk a ⊆ outerChartDisk b := fun _ hy ↦
  lt_of_lt_of_le hy (pow_le_pow_left₀ ha hab 2)

/-- A cutoff between the disks of radii `a < b`. -/
private noncomputable def planarStep (a b : ℝ) (y : ℝ × ℝ) : ℝ :=
  Real.smoothTransition ((b ^ 2 - (y.1 ^ 2 + y.2 ^ 2)) / (b ^ 2 - a ^ 2))

private theorem planarStep_smooth (a b : ℝ) : ContDiff ℝ ∞ (planarStep a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).div_const _)

private theorem planarStep_support {a b : ℝ} (hab : a ^ 2 < b ^ 2) {y : ℝ × ℝ}
    (hy : b ^ 2 ≤ y.1 ^ 2 + y.2 ^ 2) : planarStep a b y = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem planarStep_jets {a b : ℝ} (hab : a ^ 2 < b ^ 2) (hb : 0 ≤ b) (m : ℕ) :
    ∃ C, ∀ y, ‖iteratedFDeriv ℝ m (planarStep a b) y‖ ≤ C := by
  have hc : HasCompactSupport (planarStep a b) := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := -(b + 1)) (b := b + 1)).prod
      (isCompact_Icc (a := -(b + 1)) (b := b + 1))) fun y hy ↦ planarStep_support hab ?_
    by_contra! hlt
    refine hy ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg y.1, sq_nonneg y.2]
  obtain ⟨C, hC⟩ := (hc.iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
    ((planarStep_smooth a b).continuous_iteratedFDeriv (by exact_mod_cast le_top))
  exact ⟨C, hC⟩

/-- For disks with radii at least one there are cutoffs between the disks of radii
`a r` and `b r`, where `0 < a < b < 1` are fixed. Their values are in `[0, 1]` and their
derivatives are bounded uniformly in the radii. -/
theorem exists_outerChartDiskCutoffs {r : P → ℝ} (hr : ∀ i, 1 ≤ r i) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : ∃ χ : P → ℝ × ℝ → ℝ,
      OuterChartCutoffs (fun i ↦ outerChartDisk (a * r i)) (fun i ↦ outerChartDisk (b * r i)) χ ∧
        ∀ i y, χ i y ∈ Icc (0 : ℝ) 1 := by
  let c := (a + b) / 2
  have hac : a < c := by simp only [c]; linarith
  have hcb : c < b := by simp only [c]; linarith
  have hsq : a ^ 2 < c ^ 2 := pow_lt_pow_left₀ hac ha.le two_ne_zero
  have hsq' : c ^ 2 < b ^ 2 := pow_lt_pow_left₀ hcb (ha.trans hac).le two_ne_zero
  let χ : P → ℝ × ℝ → ℝ := fun i y ↦ planarStep a c ((r i)⁻¹ • y)
  have hr₀ (i : P) : 0 < r i := zero_lt_one.trans_le (hr i)
  have hscale (i : P) (y : ℝ × ℝ) : ((r i)⁻¹ • y).1 ^ 2 + ((r i)⁻¹ • y).2 ^ 2 =
      (y.1 ^ 2 + y.2 ^ 2) / r i ^ 2 := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  refine ⟨χ, ⟨fun i ↦ (planarStep_smooth a c).comp (contDiff_const_smul _), fun m ↦ ?_,
    fun i y hy ↦ ?_, fun i y hy ↦ ?_⟩, fun i y ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩
  · obtain ⟨C, hC⟩ := planarStep_jets hsq (ha.trans hac).le m
    refine ⟨C, fun i y ↦ ?_⟩
    have h := outerChart_norm_iteratedFDeriv_affine_le (planarStep_smooth a c)
      ((r i)⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr₀ i).le)]
        exact (mul_le_of_le_one_right (inv_nonneg.mpr (hr₀ i).le)
          ContinuousLinearMap.norm_id_le).trans (inv_le_one_of_one_le₀ (hr i))) 0 m y
    simp only [add_zero] at h
    exact h.trans (hC _)
  · refine Real.smoothTransition.one_of_one_le ?_
    rw [one_le_div (by linarith), hscale]
    have h₁ : (y.1 ^ 2 + y.2 ^ 2) / r i ^ 2 ≤ a ^ 2 := by
      rw [div_le_iff₀ (pow_pos (hr₀ i) 2), ← mul_pow]
      exact le_of_lt hy
    linarith
  · have h₁ : c ^ 2 < (y.1 ^ 2 + y.2 ^ 2) / r i ^ 2 := by
      refine hsq'.trans_le ?_
      rw [le_div_iff₀ (pow_pos (hr₀ i) 2), ← mul_pow]
      exact not_lt.mp hy
    have h₂ : Continuous fun y : ℝ × ℝ ↦ (y.1 ^ 2 + y.2 ^ 2) / r i ^ 2 := by fun_prop
    filter_upwards [h₂.continuousAt.eventually (lt_mem_nhds h₁)] with q hq
    refine planarStep_support hsq ?_
    rw [hscale]
    exact hq.le

/-- The transition layers of a subfamily. -/
@[expose] def OuterChartTransition.reindex (X : OuterChartTransition P) (j : P' → P) :
    OuterChartTransition P' where
  threshold := X.threshold
  size := X.size
  graph n i := X.graph n (j i)
  lower n i := X.lower n (j i)
  layer n i := X.layer n (j i)
  pot n i := X.pot n (j i)

theorem OuterChartTransitionBounds.reindex {X : OuterChartTransition P}
    (h : OuterChartTransitionBounds ε Y Q₀ c₀ X) (j : P' → P) :
    OuterChartTransitionBounds (fun i ↦ ε (j i)) (fun i ↦ Y (j i)) (fun i ↦ Q₀ (j i)) c₀
      (X.reindex j) where
  threshold_pos := h.threshold_pos
  small n i := h.small n (j i)
  moving n := by
    let j' : {i // ε (j i) ≤ X.threshold n} → {i // ε i ≤ X.threshold n} :=
      fun i ↦ ⟨j i.1, i.2⟩
    have h₁ := h.moving n
    exact ⟨h₁.one_lt, fun m ↦ (h₁.shape m).reindex j', fun m ↦ (h₁.lower m).reindex j',
      fun m ↦ (h₁.layer m).reindex j', fun i ↦ h₁.graph_mem (j' i), fun i ↦ h₁.graph_eq (j' i)⟩
  pot n m := (h.pot n m).reindex
    fun i : {i // ε (j i) ≤ X.threshold n} ↦ (⟨j i.1, i.2⟩ : {i // ε i ≤ X.threshold n})
  graph_turn n i := h.graph_turn n (j i)
  pot_turn n i := h.pot_turn n (j i)

end NLW
