module

public import NLW.Acoustic.VanishCloseLowActualJet
public import NLW.Acoustic.VanishCloseLowActualDecay

import all NLW.Acoustic.VanishCloseLowActualDecay
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products and commutators of the low operators to second order

Lemma 8.7. On fields with decay the product of two operators of orders `j` and `k` is `Op(a b) + (i
/ 2) Op({b, a})` up to an error of order `j + k - 2`. The commutator is `i Op({b, a})` up to an
error of the same order.

* `VanishCloseLowActualDecay.of_slices`: fields with bounded slices of bounded support have decay.
* `exists_lowActual_jet_comp_le`: products.
* `exists_lowActual_jet_comp_zero_le`: products of symbols with the bracket zero.
* `exists_lowActual_jet_commutator_le`: commutators.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

variable {K : Set Space} {y₀ : Space}

/-- A field with bounded time slices of bounded support has decay. -/
theorem VanishCloseLowActualDecay.of_slices {u : FT → ℂ} (hu : Measurable u)
    (hs : VanishCloseLowActualSlices u) : VanishCloseLowActualDecay u := by
  refine ⟨hu, fun t ↦ ?_⟩
  obtain ⟨R, B, hB⟩ := hs t
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
  refine ⟨(1 + |R|) ^ (4 : ℕ) * B, fun ξ ↦ ?_⟩
  by_cases h : R < ‖ξ‖
  · rw [(hB ξ).2 h, norm_zero, mul_zero]
    positivity
  · have h₁ : J ξ ≤ 1 + |R| := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith only [norm_nonneg ξ, not_lt.1 h, le_abs_self R, abs_nonneg R]
    exact mul_le_mul (pow_le_pow_left₀ (japaneseBracket_pos ξ).le h₁ _) (hB ξ).1 (norm_nonneg _)
      (by positivity)

private theorem family_op (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j M : ℝ} {a : Sym}
    (ha : VanishCloseLowActualSymbol K y₀ j M a) :
    ∃ D, VanishCloseLowActualFamily (fun t ↦ vanishCloseLowActualAmp y₀ (a t)) j D :=
  let ⟨D, _, h⟩ := exists_lowActual_family hK hy₀ ha.nonneg
  ⟨D, h a ha⟩

theorem vanishCloseLowActualOp_symbol_smul (y₀ : Space) (c : ℂ) (a : Sym) (u : FT → ℂ) (x : FT) :
    Op y₀ (fun t y ξ ↦ c * a t y ξ) u x = c * Op y₀ a u x :=
  vanishCloseLowActualOp_amp_smul y₀ (fun _ ↦ c) a u x

/-- The product of two operators with the second term, on fields with bounded slices. -/
private theorem exists_comp_slices_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j k r r' M : ℝ}
    (hM : 0 ≤ M) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3) (hr : r' = r + (j + k - 2))
    (hrr : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Sym} {u : FT → ℂ} {ε : ℝ}, VanishCloseLowActualJet K y₀ j M a →
      VanishCloseLowActualJet K y₀ k M b → VanishCloseLowActualSlices u → Le r' u ε → Le r
        (fun x ↦ Op y₀ a (Op y₀ b u) x - Op y₀ (fun t y ξ ↦ a t y ξ * b t y ξ) u x -
          Complex.I / 2 * Op y₀ (vanishCloseLowActualPoisson b a) u x) (C * ε) := by
  obtain ⟨A, hA₀, hA⟩ := exists_lowActual_family hK hy₀ (j := j) hM
  obtain ⟨B, hB₀, hB⟩ := exists_lowActual_family hK hy₀ (j := k) hM
  refine ⟨vanishCloseLowActualMoment ^ 2 * (A * B), by positivity, fun {a b u ε} ha hb hus hu ↦ ?_⟩
  have hp := (hb.poisson ha).const_mul (c := fun _ ↦ Complex.I / 2) measurable_const
    fun _ ↦ le_rfl
  obtain ⟨_, hC⟩ := family_op hK hy₀ (ha.symbol.mul hb.symbol)
  obtain ⟨_, hD⟩ := family_op hK hy₀ hp
  have h := hu.comp_second (hA _ ha.symbol) (hB _ hb.symbol) hC hD hj hk
    (P := fun t ↦ uncurry (a t)) (Q := fun t ↦ uncurry (b t))
    (fun t y ξ ↦ by rw [ha.symbol.symbol hK, hb.symbol.symbol hK, (ha.symbol.mul hb.symbol).symbol hK])
    ha.differentiable hb.differentiable (fun t y ξ ↦ ha.symbol.symbol hK t y ξ)
    (fun t y ξ ↦ hb.symbol.symbol hK t y ξ) (fun t y ξ ↦ hp.symbol hK t y ξ) hus hr hrr
  refine (congrArg (Le r · _) (funext fun x ↦ ?_)).mp h
  rw [← vanishCloseLowActualOp_symbol_smul]
  rfl

/-- The product of two operators on fields with decay is the operator of the product, plus the
operator of `(i / 2) {b, a}`, with an error of two orders less. -/
theorem exists_lowActual_jet_comp_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j k r r' M : ℝ}
    (hM : 0 ≤ M) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3) (hjk : j + k ∈ Icc (-3 : ℝ) 4)
    (hr : r' = r + (j + k - 2)) (hrr : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Sym} {u : FT → ℂ} {ε : ℝ}, VanishCloseLowActualJet K y₀ j M a →
      VanishCloseLowActualJet K y₀ k M b → VanishCloseLowActualDecay u → Le r' u ε → Le r
        (fun x ↦ Op y₀ a (Op y₀ b u) x - Op y₀ (fun t y ξ ↦ a t y ξ * b t y ξ) u x -
          Complex.I / 2 * Op y₀ (vanishCloseLowActualPoisson b a) u x) (C * ε) := by
  obtain ⟨C, hC₀, hC⟩ := exists_comp_slices_le hK hy₀ hM hj hk hr hrr
  refine ⟨C, hC₀, fun {a b u ε} ha hb hud hu ↦ ?_⟩
  obtain ⟨_, hA⟩ := family_op hK hy₀ ha.symbol
  obtain ⟨_, hB⟩ := family_op hK hy₀ hb.symbol
  obtain ⟨_, hD⟩ := family_op hK hy₀ (ha.symbol.mul hb.symbol)
  obtain ⟨_, hP⟩ := family_op hK hy₀ (hb.poisson ha)
  have hj' : |j| ≤ 4 := abs_le.2 ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have hk' : |k| ≤ 4 := abs_le.2 ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hjk' : |j + k| ≤ 4 := abs_le.2 ⟨by linarith only [hjk.1], hjk.2⟩
  have hkj : |k + j - 1| ≤ 4 := abs_le.2 ⟨by linarith only [hjk.1], by linarith only [hjk.2]⟩
  refine .of_tendsto (fun n ↦ hC ha hb (hud.truncate_slices n)
    (VanishCloseLowActualDecay.le_truncate hu n)) ?_ fun x ↦ ?_
  · exact ((measurable_vanishCloseLowActualOp hA.measurable (hud.op hB hk').measurable).sub
      (measurable_vanishCloseLowActualOp hD.measurable hud.measurable)).sub
        ((measurable_vanishCloseLowActualOp hP.measurable hud.measurable).const_mul _)
  · exact ((hud.tendsto_op_op_truncate hA hB hj' hk' x).sub
      (hud.tendsto_op_truncate hD hjk' x)).sub ((hud.tendsto_op_truncate hP hkj x).const_mul _)

/-- The product of two operators whose symbols have the bracket zero. -/
theorem exists_lowActual_jet_comp_zero_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j k r r' M : ℝ}
    (hM : 0 ≤ M) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3) (hjk : j + k ∈ Icc (-3 : ℝ) 4)
    (hr : r' = r + (j + k - 2)) (hrr : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Sym} {u : FT → ℂ} {ε : ℝ}, VanishCloseLowActualJet K y₀ j M a →
      VanishCloseLowActualJet K y₀ k M b →
      (∀ t y ξ, vanishCloseLowActualPoisson b a t y ξ = 0) →
      VanishCloseLowActualDecay u → Le r' u ε → Le r
        (fun x ↦ Op y₀ a (Op y₀ b u) x - Op y₀ (fun t y ξ ↦ a t y ξ * b t y ξ) u x) (C * ε) := by
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_jet_comp_le hK hy₀ hM hj hk hjk hr hrr
  refine ⟨C, hC₀, fun {a b u ε} ha hb h₀ hud hu ↦ ?_⟩
  refine (congrArg (Le r · _) (funext fun x ↦ ?_)).mp (hC ha hb hud hu)
  have h : vanishCloseLowActualPoisson b a = fun t y ξ ↦ 0 * vanishCloseLowActualPoisson b a t y ξ :=
    funext fun t ↦ funext fun y ↦ funext fun ξ ↦ by rw [h₀, mul_zero]
  rw [h, vanishCloseLowActualOp_symbol_smul, zero_mul, mul_zero, sub_zero]

/-- The commutator of two operators is the operator of `i {b, a}` with an error of two orders less. -/
theorem exists_lowActual_jet_commutator_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j k r r' M : ℝ}
    (hM : 0 ≤ M) (hj : j ∈ Icc (-2 : ℝ) 3) (hk : k ∈ Icc (-2 : ℝ) 3) (hjk : j + k ∈ Icc (-3 : ℝ) 4)
    (hr : r' = r + (j + k - 2)) (hrr : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Sym} {u : FT → ℂ} {ε : ℝ}, VanishCloseLowActualJet K y₀ j M a →
      VanishCloseLowActualJet K y₀ k M b → VanishCloseLowActualDecay u → Le r' u ε → Le r
        (fun x ↦ Op y₀ a (Op y₀ b u) x - Op y₀ b (Op y₀ a u) x -
          Complex.I * Op y₀ (vanishCloseLowActualPoisson b a) u x) (C * ε) := by
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_jet_comp_le hK hy₀ hM hj hk hjk hr hrr
  obtain ⟨C', hC₀', hC'⟩ := exists_lowActual_jet_comp_le hK hy₀ hM hk hj (by rwa [add_comm])
    (by rw [hr]; ring) hrr
  refine ⟨C + C', add_nonneg hC₀ hC₀', fun {a b u ε} ha hb hud hu ↦ ?_⟩
  have h := (hC ha hb hud hu).sub (hC' hb ha hud hu)
  rw [← add_mul] at h
  refine (congrArg (Le r · _) (funext fun x ↦ ?_)).mp h
  have h₁ : (fun t y ξ ↦ b t y ξ * a t y ξ : Sym) = fun t y ξ ↦ a t y ξ * b t y ξ :=
    funext fun t ↦ funext fun y ↦ funext fun ξ ↦ mul_comm _ _
  have h₂ : vanishCloseLowActualPoisson a b = fun t y ξ ↦
      -1 * vanishCloseLowActualPoisson b a t y ξ :=
    funext fun t ↦ funext fun y ↦ funext fun ξ ↦ by
      rw [vanishCloseLowActualPoisson_swap, neg_one_mul]
  rw [h₁, h₂, vanishCloseLowActualOp_symbol_smul]
  ring

end NLW
