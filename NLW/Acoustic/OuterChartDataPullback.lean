module

public import NLW.Acoustic.OuterChartDataSegment

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Evaluation of profiles in the scaled radius on moving graphs

Section 4.4, after (4.20): a function of the scaled radius, the slow position and the angles with
bounded derivatives, evaluated on a graph with bounded scaled derivatives of positive order, has
bounded derivatives in `∂` and `ε ∂_s`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n : ℕ} {ε : P → ℝ} {Ω : P → Set OuterChartPoint}

/-- Linear functions with bounded values on the scaled letters. -/
theorem OuterChartSlope.linear (L : P → OuterChartPoint →L[ℝ] ℝ) {C : ℝ}
    (hL : ∀ i c, |L i (outerScaledLetter (ε i) c)| ≤ C) : OuterChartSlope n ε Ω fun i z ↦ L i z := by
  refine (OuterChartSlope.of_letters (n := n) (fun i ↦ (L i).contDiff) fun c ↦ ?_).mono (Nat.le_succ n)
  have h (i : P) : inwardTraceDirectional (outerScaledLetter (ε i) c) (fun z ↦ L i z) =
      fun _ ↦ L i (outerScaledLetter (ε i) c) := by
    funext z
    exact congrArg (fun M : OuterChartPoint →L[ℝ] ℝ ↦ M (outerScaledLetter (ε i) c)) (L i).fderiv
  simp only [h]
  exact OuterBounded.const fun i ↦ hL i c

/-- The rescaled evolution variable `-s / ε`. -/
theorem outerChartSlope_time (hε : ∀ i, 0 < ε i) :
    OuterChartSlope n ε Ω fun i (z : OuterChartPoint) ↦ -z.1 / ε i := by
  have h := OuterChartSlope.linear (n := n) (ε := ε) (Ω := Ω) (fun i ↦
    -(ε i)⁻¹ • ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters) (C := 1) fun i c ↦ by
      change |-(ε i)⁻¹ * (outerScaledLetter (ε i) c).1| ≤ 1
      cases c with
      | none =>
        change |-(ε i)⁻¹ * ε i| ≤ 1
        rw [neg_mul, inv_mul_cancel₀ (hε i).ne', abs_neg, abs_one]
      | some j =>
        change |-(ε i)⁻¹ * 0| ≤ 1
        rw [mul_zero, abs_zero]
        exact zero_le_one
  have he : (fun (i : P) (z : OuterChartPoint) ↦ -z.1 / ε i) = fun i z ↦
      (-(ε i)⁻¹ • ContinuousLinearMap.fst ℝ ℝ InwardTraceParameters) z := by
    funext i z
    change _ = -(ε i)⁻¹ * z.1
    rw [neg_mul, neg_div, div_eq_inv_mul]
  rw [he]
  exact h

private theorem slope_coordinate (L : InwardTraceParameters →L[ℝ] ℝ) :
    OuterChartSlope n ε Ω fun _ z ↦ L z.2 := by
  refine OuterChartSlope.linear (fun _ ↦ L.comp (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters))
    (C := ∑ j, |L (outerChartDirection j)|) fun i c ↦ ?_
  cases c with
  | none =>
    change |L 0| ≤ _
    rw [map_zero, abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  | some j =>
    exact Finset.single_le_sum (f := fun j ↦ |L (outerChartDirection j)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)

private noncomputable def parameterCoordinate : Fin 4 → InwardTraceParameters →L[ℝ] ℝ
  | 0 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  | 1 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  | 2 => (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  | 3 => (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

private def parameterBasis : Fin 4 → InwardTraceParameters
  | 0 => ((1, 0), 0)
  | 1 => ((0, 1), 0)
  | 2 => (0, (1, 0))
  | 3 => (0, (0, 1))

private theorem parameter_sum (y : InwardTraceParameters) :
    ∑ k, parameterCoordinate k y • parameterBasis k = y := by
  rcases y with ⟨⟨a, b⟩, c, d⟩
  simp [Fin.sum_univ_four, parameterCoordinate, parameterBasis]

variable {x h : P → OuterChartPoint → ℝ}

/-- Evaluation on a graph over the slow position and the angles. -/
theorem OuterChartJetBounded.on_graph {V K : P → Set OutgoingJetPoint} {g : P → OutgoingJetPoint → ℝ}
    (hg : OuterChartJetBounded n V K g) (hV : ∀ i, IsOpen (V i)) (hKV : ∀ i, K i ⊆ V i)
    (hx : OuterChartSlope n ε Ω x) (hmap : ∀ i z, (x i z, z.2) ∈ V i)
    (hK : ∀ i, ∀ z ∈ Ω i, (x i z, z.2) ∈ K i) :
    OuterBounded n ε Ω fun i z ↦ g i (x i z, z.2) := by
  refine hg.comp hV hKV (κ := Option (Fin 4)) (u := fun k i z ↦
    k.elim (x i z) fun k ↦ parameterCoordinate k z.2) (fun k ↦ ?_)
    (fun k ↦ k.elim (1, 0) fun k ↦ (0, parameterBasis k)) (U := fun i z ↦ (x i z, z.2))
    (fun i z ↦ ?_) hmap hK
  · cases k with
    | none => exact hx
    | some k => exact slope_coordinate (parameterCoordinate k)
  · rw [Fintype.sum_option]
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Option.elim, Prod.smul_mk, smul_zero, Prod.snd_add, Prod.snd_sum, zero_add]
      exact (parameter_sum z.2).symm

/-- Evaluation on a graph together with a radial increment. -/
theorem OuterChartJetBounded.on_graph_segment {V K : P → Set (OutgoingJetPoint × ℝ)}
    {g : P → OutgoingJetPoint × ℝ → ℝ} (hg : OuterChartJetBounded n V K g) (hV : ∀ i, IsOpen (V i))
    (hKV : ∀ i, K i ⊆ V i) (hx : OuterChartSlope n ε Ω x) (hh : OuterChartSlope n ε Ω h)
    (hmap : ∀ i z, ((x i z, z.2), h i z) ∈ V i)
    (hK : ∀ i, ∀ z ∈ Ω i, ((x i z, z.2), h i z) ∈ K i) :
    OuterBounded n ε Ω fun i z ↦ g i ((x i z, z.2), h i z) := by
  refine hg.comp hV hKV (κ := Option (Option (Fin 4))) (u := fun k i z ↦
    k.elim (h i z) fun k ↦ k.elim (x i z) fun k ↦ parameterCoordinate k z.2) (fun k ↦ ?_)
    (fun k ↦ k.elim (0, 1) fun k ↦ (k.elim (1, 0) fun k ↦ (0, parameterBasis k), 0))
    (U := fun i z ↦ ((x i z, z.2), h i z)) (fun i z ↦ ?_) hmap hK
  · rcases k with _ | _ | k
    · exact hh
    · exact hx
    · exact slope_coordinate (parameterCoordinate k)
  · rw [Fintype.sum_option, Fintype.sum_option]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [Prod.fst_sum]
    · simp only [Option.elim, Prod.smul_mk, smul_zero, Prod.snd_add, Prod.snd_sum, zero_add,
        Prod.fst_add, Prod.fst_sum]
      exact (parameter_sum z.2).symm
    · simp [Prod.snd_sum]

end NLW
