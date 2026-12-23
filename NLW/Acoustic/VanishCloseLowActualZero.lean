module

public import NLW.Acoustic.VanishCloseLowActualDecay

import all NLW.Acoustic.VanishCloseLowActualDecay
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Operators of nonpositive order on fields with bounded slices

Lemma 8.11. The signed fields have bounded time slices but no decay in the frequency at a fixed
time. Operators of nonpositive order preserve such fields, and the estimate of the product of two of
them holds on such fields.

* `VanishCloseLowActualBounded.op_nonpos`: operators of nonpositive order preserve bounded slices.
* `exists_lowActual_symbol_comp_bounded_le`: products of operators of nonpositive order.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

namespace VanishCloseLowActualBounded

variable {u : FT → ℂ} {q f : Sym} {j k C D : ℝ}

private theorem norm_op_nonpos_le (hq : VanishCloseLowActualFamily q j C) (hj : j ≤ 0) {F : FT → ℂ}
    {t B : ℝ} (hB : ∀ ξ, ‖F (t, ξ)‖ ≤ B) (ξ : Space) :
    ‖vanishCloseLowActualOp q F (t, ξ)‖ ≤ ∫ _ : Space, C * B ∂ν₀ := by
  have := isFiniteMeasure_highSignedShiftMeasure
  refine norm_integral_le_of_norm_le (integrable_const _) (.of_forall fun z ↦ ?_)
  change ‖q t z (ξ - (1 / 2 : ℝ) • z) * F (t, ξ - z)‖ ≤ _
  rw [norm_mul]
  refine mul_le_mul ((hq.norm_le _ _ _).trans (mul_le_of_le_one_right hq.nonneg ?_)) (hB _)
    (norm_nonneg _) hq.nonneg
  exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_japaneseBracket _) hj

/-- Operators of nonpositive order preserve the fields with bounded slices. -/
theorem op_nonpos (hu : VanishCloseLowActualBounded u) (hq : VanishCloseLowActualFamily q j C)
    (hj : j ≤ 0) : VanishCloseLowActualBounded (vanishCloseLowActualOp q u) :=
  ⟨measurable_vanishCloseLowActualOp hq.measurable hu.measurable, fun t ↦
    let ⟨_, hB⟩ := hu.bound t
    ⟨_, norm_op_nonpos_le hq hj hB⟩⟩

private theorem truncate_slices (h : VanishCloseLowActualBounded u) (n : ℕ) :
    VanishCloseLowActualSlices (VanishCloseLowActualDecay.truncate u n) := fun t ↦ by
  obtain ⟨B, hB⟩ := h.bound t
  refine ⟨n, B, fun ξ ↦ ⟨(VanishCloseLowActualDecay.norm_truncate_le u n _).trans (hB ξ),
    fun hξ ↦ ?_⟩⟩
  exact indicator_of_notMem (fun hm ↦ (hξ.trans_le (norm_le_japaneseBracket ξ)).not_ge hm) _

private theorem tendsto_op_truncate (h : VanishCloseLowActualBounded u)
    (hq : VanishCloseLowActualFamily q j C) (hj : |j| ≤ 4) (x : FT) :
    Tendsto (fun n ↦ vanishCloseLowActualOp q (VanishCloseLowActualDecay.truncate u n) x) atTop
      (𝓝 (vanishCloseLowActualOp q u x)) := by
  obtain ⟨B, hB⟩ := h.bound x.1
  exact VanishCloseLowActualDecay.tendsto_op hq hj
    (fun n ↦ h.measurable.indicator (VanishCloseLowActualDecay.measurableSet_truncate n))
    (fun n ξ ↦ (VanishCloseLowActualDecay.norm_truncate_le u n _).trans (hB ξ))
    (fun ξ ↦ VanishCloseLowActualDecay.tendsto_truncate u _) x.2

private theorem tendsto_op_op_truncate (h : VanishCloseLowActualBounded u)
    (hq : VanishCloseLowActualFamily q j C) (hf : VanishCloseLowActualFamily f k D) (hj : |j| ≤ 4)
    (hk : |k| ≤ 4) (hk₀ : k ≤ 0) (x : FT) :
    Tendsto (fun n ↦ vanishCloseLowActualOp q
      (vanishCloseLowActualOp f (VanishCloseLowActualDecay.truncate u n)) x) atTop
      (𝓝 (vanishCloseLowActualOp q (vanishCloseLowActualOp f u) x)) := by
  obtain ⟨B, hB⟩ := h.bound x.1
  refine VanishCloseLowActualDecay.tendsto_op (t := x.1) hq hj (fun n ↦
    measurable_vanishCloseLowActualOp hf.measurable
      (h.measurable.indicator (VanishCloseLowActualDecay.measurableSet_truncate n)))
    (fun n ↦ norm_op_nonpos_le hf hk₀ fun ξ ↦
      (VanishCloseLowActualDecay.norm_truncate_le u n _).trans (hB ξ))
    (fun ξ ↦ tendsto_op_truncate h hf hk _) x.2

end VanishCloseLowActualBounded

variable {K : Set Space} {y₀ : Space}

/-- The quantization of a symbol of nonpositive order preserves the fields with bounded slices. -/
theorem VanishCloseLowActualSymbol.op_bounded {j M : ℝ} {s : Sym} {u : FT → ℂ}
    (hs : VanishCloseLowActualSymbol K y₀ j M s) (hK : IsCompact K) (hy₀ : y₀ ∉ K) (hj : j ≤ 0)
    (hu : VanishCloseLowActualBounded u) : VanishCloseLowActualBounded (Op y₀ s u) :=
  let ⟨_, _, hD⟩ := exists_lowActual_family hK hy₀ (j := j) hs.nonneg
  hu.op_nonpos (hD _ hs) hj

/-- The product of two symbols of nonpositive order on fields with bounded slices, with an error of
one order less. -/
theorem exists_lowActual_symbol_comp_bounded_le (hK : IsCompact K) (hy₀ : y₀ ∉ K) {j k r r' M : ℝ}
    (hM : 0 ≤ M) (hj : j ∈ Icc (-2 : ℝ) 0) (hk : k ∈ Icc (-2 : ℝ) 0) (hr : r' = r + (j + k - 1))
    (hrr : |r| + |r'| ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : Sym} {u : FT → ℂ} {ε : ℝ}, VanishCloseLowActualSymbol K y₀ j M a →
      VanishCloseLowActualSymbol K y₀ k M b → VanishCloseLowActualBounded u → Le r' u ε → Le r
        (fun x ↦ Op y₀ a (Op y₀ b u) x - Op y₀ (fun t y ξ ↦ a t y ξ * b t y ξ) u x) (C * ε) := by
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_symbol_comp_le hK hy₀ hM
    ⟨hj.1, hj.2.trans (by norm_num)⟩ ⟨hk.1, hk.2.trans (by norm_num)⟩ hr hrr
  refine ⟨C, hC₀, fun {a b u ε} ha hb hub hu ↦ ?_⟩
  obtain ⟨_, _, hA⟩ := exists_lowActual_family hK hy₀ (j := j) hM
  obtain ⟨_, _, hB⟩ := exists_lowActual_family hK hy₀ (j := k) hM
  obtain ⟨_, _, hD⟩ := exists_lowActual_family hK hy₀ (j := j + k) (ha.mul hb).nonneg
  have hj' : |j| ≤ 4 := abs_le.2 ⟨by linarith only [hj.1], by linarith only [hj.2]⟩
  have hk' : |k| ≤ 4 := abs_le.2 ⟨by linarith only [hk.1], by linarith only [hk.2]⟩
  have hjk : |j + k| ≤ 4 :=
    abs_le.2 ⟨by linarith only [hj.1, hk.1], by linarith only [hj.2, hk.2]⟩
  refine .of_tendsto (fun n ↦ hC ha hb (hub.truncate_slices n)
    (VanishCloseLowActualDecay.le_truncate hu n)) ?_ fun x ↦ ?_
  · exact ((hub.op_nonpos (hB _ hb) hk.2).op_nonpos (hA _ ha) hj.2).measurable.sub
      (measurable_vanishCloseLowActualOp (hD _ (ha.mul hb)).measurable hub.measurable)
  · exact (hub.tendsto_op_op_truncate (hA _ ha) (hB _ hb) hj' hk' hk.2 x).sub
      (hub.tendsto_op_truncate (hD _ (ha.mul hb)) hjk x)

end NLW
