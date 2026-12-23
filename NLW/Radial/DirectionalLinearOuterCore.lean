module

public import NLW.Radial.DirectionalLinearCore
public import NLW.Radial.DirectionalLinearOuterNorm
public import NLW.Radial.DirectionalLinearProblem
public import NLW.Radial.JoinedLinearOrderLarge

import NLW.Radial.JoinedLinearDefsOuterField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The averaged perturbation on the outer interval at fixed parameters

Section 5.6. On the outer interval the averaged perturbation consists of the terms `Π_τ V Π_τ`,
where `V` is `∂_x P₁ ∂_x` or the small operator with the cutoff. Under the hypotheses of
`isLineCore_large` and `isLineCore_small`, both are of second order in `∂_x`, `D₀` and the scaled
rotations, and their values vanish outside an interval `[x₁, x₂]` which corresponds to `1/4 ≤ κ ≤
1.3 K`. At fixed parameters, for a fixed width `0 < τ ≤ s₀ ≤ 1` all directional derivatives of `Π_τ
V Π_τ F` are bounded in `L²` by `F` over the interval enlarged by `s₀`. The difference `Π_τ V Π_τ F
- V F` is `O(τ)` with a loss of three directional derivatives.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

namespace JoinedParams

variable (q : JoinedParams)

section Support

theorem outerField_support {C : Set ℝ} (hC : IsClosed C) {f : Smooth} (hf : JoinedRadialSupport C f)
    (j : Option (Option (Fin 3))) : JoinedRadialSupport C (q.outerField j f) := by
  rcases j with - | - | i
  · exact hf.radial hC
  · intro z hz
    change q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) f : Outer → ℝ) z +
      q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) f : Outer → ℝ) z = 0
    rw [hf.letter hC q.S (Sum.inl 0) z hz, hf.letter hC q.S (Sum.inl 1) z hz, mul_zero, mul_zero, add_zero]
  · exact hf.letter hC q.S (Sum.inr i)

/-- The norm over any interval of a function supported in `[a, b]` is at most the norm over `[a, b]`. -/
theorem lineWindowNorm_le_of_support {a b a' b' : ℝ} {f : Smooth} (hf : JoinedRadialSupport (Icc a b) f) :
    q.lineWindowNorm a' b' f ≤ q.lineWindowNorm a b f := by
  have hsq (a b : ℝ) : ENNReal.ofReal (q.lineWindowNorm a b f) ^ (2 : ℝ) =
      ∫⁻ z in Icc a b ×ˢ univ, ‖(f : Outer → ℝ) z‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) :=
    (lineKernel_ofReal_sq (q.lineWindowMeasure_memLp a b) f).trans (q.lintegral_lineWindowMeasure a b _)
  refine lineKernel_le_of_sq (q.lineWindowMeasure_memLp a' b') (apply_nonneg _ _) ?_
  rw [hsq a b, q.lintegral_lineWindowMeasure]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [← lintegral_indicator (measurableSet_Icc.prod MeasurableSet.univ)]
  refine lintegral_congr fun z => ?_
  by_cases hz : z.1 ∈ Icc a b
  · have hz' : z ∈ Icc a b ×ˢ (univ : Set Cell) := ⟨hz, mem_univ _⟩
    rw [indicator_of_mem hz']
  · have hz' : z ∉ Icc a b ×ˢ (univ : Set Cell) := fun h => hz h.1
    rw [indicator_of_notMem hz', hf z hz, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]

theorem lineWindowJet_le_of_support {a b a' b' : ℝ} (k : ℕ) {f : Smooth}
    (hf : JoinedRadialSupport (Icc a b) f) : smallJet (q.lineWindowNorm a' b') q.outerField k f ≤
      smallJet (q.lineWindowNorm a b) q.outerField k f := by
  induction k generalizing f with
  | zero => exact q.lineWindowNorm_le_of_support hf
  | succ k ih =>
    exact add_le_add (q.lineWindowNorm_le_of_support hf)
      (sum_le_sum fun j _ => ih (q.outerField_support isClosed_Icc hf j))

/-- The norm over an interval increases with the interval. -/
theorem lineWindowNorm_mono {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') (f : Smooth) :
    q.lineWindowNorm a b f ≤ q.lineWindowNorm a' b' f := by
  refine lineKernel_le_of_sq (q.lineWindowMeasure_memLp a b) (apply_nonneg _ _) ?_
  refine le_trans ?_ (lineKernel_ofReal_sq (q.lineWindowMeasure_memLp a' b') f).ge
  rw [q.lintegral_lineWindowMeasure, q.lintegral_lineWindowMeasure]
  exact lintegral_mono_set (prod_mono (Icc_subset_Icc ha hb) subset_rfl)

/-- The norm over an interval is at most the sum of the norms over two intervals which cover it. -/
theorem lineWindowNorm_le_add {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (f : Smooth) :
    q.lineWindowNorm a c f ≤ q.lineWindowNorm a b f + q.lineWindowNorm b c f := by
  have h₁ : 0 ≤ q.lineWindowNorm a b f := apply_nonneg _ _
  have h₂ : 0 ≤ q.lineWindowNorm b c f := apply_nonneg _ _
  have hsq (a b : ℝ) : ENNReal.ofReal (q.lineWindowNorm a b f) ^ (2 : ℝ) =
      ∫⁻ z in Icc a b ×ˢ univ, ‖(f : Outer → ℝ) z‖ₑ ^ (2 : ℝ)
        ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) :=
    (lineKernel_ofReal_sq (q.lineWindowMeasure_memLp a b) f).trans (q.lintegral_lineWindowMeasure a b _)
  refine lineKernel_le_of_sq (q.lineWindowMeasure_memLp a c) (add_nonneg h₁ h₂) ?_
  rw [q.lintegral_lineWindowMeasure, ← Icc_union_Icc_eq_Icc hab hbc, union_prod]
  refine (lintegral_union_le _ _ _).trans ?_
  rw [← hsq, ← hsq, ENNReal.ofReal_add h₁ h₂]
  exact ENNReal.add_rpow_le_rpow_add _ _ one_le_two

end Support

/-- The left end `(1/4 - 1) / ε` of the support of the perturbation, `κ = 1/4`. -/
@[expose] noncomputable def lineCoreLeft : ℝ := (1 / 4 - 1) / q.ε

/-- The right end `(1.3 K - 1) / ε` of the support of the perturbation, `κ = 1.3 K`. -/
@[expose] noncomputable def lineCoreRight : ℝ := (13 / 10 * q.K - 1) / q.ε

/-- An operator of second order in `∂_x`, `D₀` (`∂_Ω` in the paper) and the scaled rotations whose
values are supported in `1/4 ≤ κ ≤ 1.3 K`, and which preserves the periodic functions. -/
structure IsLineCore (V : Smooth →ₗ[ℝ] Smooth) : Prop where
  order : ∀ a b : ℝ, LineOrder (q.lineWindowNorm a b) q.outerField 2 V
  support : ∀ u, JoinedRadialSupport (Icc q.lineCoreLeft q.lineCoreRight) (V u)
  periodic : ∀ u ∈ smallPeriodic, V u ∈ smallPeriodic

theorem lineWindow_multiplier (a b : ℝ) : LineMultiplier (q.lineWindowNorm a b) :=
  lineMultiplier_weighted (q.lineWindowMeasure_memLp a b) (isCompact_Icc.prod isCompact_smallCellSet)
    (q.lineWindowMeasure_ae_mem a b)

/-- The large term `∂_x P₁ ∂_x`. -/
@[expose] noncomputable def lineLargeCore (P₁ : Smooth) : Smooth →ₗ[ℝ] Smooth :=
  joinedSmoothRadial.toLinearMap ∘ₗ LinearMap.mulLeft ℝ P₁ ∘ₗ joinedSmoothRadial.toLinearMap

/-- The small operator with the cutoff on the outer interval. -/
@[expose] noncomputable def lineSmallCore (E : JoinedSmallOperator) : Smooth →ₗ[ℝ] Smooth :=
  LinearMap.mulLeft ℝ q.innerCutoff ∘ₗ q.smallOuter E

private theorem support_mono {C C' : Set ℝ} (h : C ⊆ C') {f : Smooth} (hf : JoinedRadialSupport C f) :
    JoinedRadialSupport C' f := fun z hz => hf z fun h' => hz (h h')

/-- The large term is a core for a periodic coefficient supported in `1/2 ≤ κ ≤ K/2`. -/
theorem isLineCore_large {P₁ : Smooth} (hP₁ : P₁ ∈ smallPeriodic)
    (hP : JoinedRadialSupport (Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε)) P₁) :
    q.IsLineCore (lineLargeCore P₁) where
  order a b := by
    have h := (lineOrder_field (p := q.lineWindowNorm a b) (D := q.outerField) none).comp
      (((q.lineWindow_multiplier a b).order (D := q.outerField) P₁).comp
        (lineOrder_field (p := q.lineWindowNorm a b) (D := q.outerField) none))
    exact h.mono (by norm_num)
  support u := by
    have hsub : Icc (-(1 / 2) / q.ε) ((q.K / 2 - 1) / q.ε) ⊆ Icc q.lineCoreLeft q.lineCoreRight :=
      Icc_subset_Icc (div_le_div_of_nonneg_right (by norm_num) q.eps_pos.le)
        (div_le_div_of_nonneg_right (by linarith only [q.K_pos]) q.eps_pos.le)
    exact ((support_mono hsub (joinedLinearOrder_support_mul hP _))).radial isClosed_Icc
  periodic u hu := radial_mem_smallPeriodic (mul_mem hP₁ (radial_mem_smallPeriodic hu))

/-- The small operator with the cutoff is a core for periodic coefficients which vanish for
`κ < 1/4`. -/
theorem isLineCore_small {E : JoinedSmallOperator} (hE : E.OuterForall (· ∈ smallPeriodic))
    (hE₀ : E.OuterForall fun e => ∀ z : Outer, 1 + q.ε * z.1 < 1 / 4 → (e : Outer → ℝ) z = 0) :
    q.IsLineCore (q.lineSmallCore E) where
  order a b := (((q.lineWindow_multiplier a b).order q.innerCutoff).comp
    ((q.lineWindow_multiplier a b).second_order E.outer₂ E.outer₁ E.outer₀)).mono (by norm_num)
  support u z hz := by
    change (q.innerCutoff : Outer → ℝ) z * (q.smallOuter E u : Outer → ℝ) z = 0
    rcases lt_or_ge z.1 q.lineCoreLeft with h | h
    · have hκ : 1 + q.ε * z.1 < 1 / 4 := by
        have h₁ := (lt_div_iff₀ q.eps_pos).1 h
        linarith only [h₁, mul_comm z.1 q.ε]
      have hmul (e v : Smooth) (he : (e : Outer → ℝ) z = 0) : ((e * v : Smooth) : Outer → ℝ) z = 0 := by
        change (e : Outer → ℝ) z * (v : Outer → ℝ) z = 0
        rw [he, zero_mul]
      have h₀ : (q.smallOuter E u : Outer → ℝ) z = 0 := by
        rw [q.smallOuter_apply]
        have hs {ι : Type} [Fintype ι] (v : ι → Smooth) (hv : ∀ i, (v i : Outer → ℝ) z = 0) :
            ((∑ i, v i : Smooth) : Outer → ℝ) z = 0 := by
          rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
          exact sum_eq_zero fun i _ => hv i
        have h₁ := hs (fun k => ∑ n, E.outer₂ k n * q.outerField k (q.outerField n u))
          fun k => hs _ fun n => hmul _ _ (hE₀.1 k n z hκ)
        have h₂ := hs (fun k => E.outer₁ k * q.outerField k u) fun k => hmul _ _ (hE₀.2.1 k z hκ)
        have h₃ := hmul E.outer₀ u (hE₀.2.2 z hκ)
        change (_ : ℝ) + (_ : ℝ) + (_ : ℝ) = 0
        rw [h₁, h₂, h₃, add_zero, add_zero]
      rw [h₀, mul_zero]
    · have h' : q.lineCoreRight < z.1 := lt_of_not_ge fun h' => hz ⟨h, h'⟩
      have hκ : 13 * q.K / 10 ≤ 1 + q.ε * z.1 := by
        have h₁ := (div_lt_iff₀ q.eps_pos).1 h'
        linarith only [h₁, mul_comm z.1 q.ε]
      have h₀ : (q.innerCutoff : Outer → ℝ) z = 0 := joinedShellErrorCutoff_eq_zero q.K_pos hκ
      rw [h₀, zero_mul]
  periodic u hu := mul_mem (radialFunction_mem_smallPeriodic _) (q.smallOuter_periodic hE hu)

/-- The averaged small operator is the average of its core. -/
theorem directionalOuterPart_eq_core (E : JoinedSmallOperator) (τ : ℝ) (F : Smooth) :
    q.directionalOuterPart E τ F = directionalOuterAverage q.S q.Ω τ
      (q.lineSmallCore E (directionalOuterAverage q.S q.Ω τ F)) := rfl

/-- The averaged large term with `j₀ = 0` is the average of its core. -/
theorem directionalCalculus_T_eq_core (P₁ : Smooth) (τ : ℝ) (F : Smooth) :
    (q.directionalCalculus P₁ τ).T 0 F = directionalOuterAverage q.S q.Ω τ
      (lineLargeCore P₁ (directionalOuterAverage q.S q.Ω τ F)) := by
  rw [directionalCalculus_T, zero_smul, add_zero, directionalOuterAverage_radial q.S_pos,
    ← directionalOuterAverage_radial q.S_pos q.Ω τ F]
  rfl

variable {q}

section Average

variable {V : Smooth →ₗ[ℝ] Smooth} (hV : q.IsLineCore V) {s₀ : ℝ} (hs₀ : s₀ ≤ 1)

include hV hs₀

/-- Section 5.6, step 2 of the proof of Proposition 5.3: for a fixed width `0 < τ ≤ s₀ ≤ 1` the
averaged core `Π_τ V Π_τ` is bounded with all directional derivatives, over any interval, by the
function over the interval `[x₁, x₂]` enlarged by `s₀`, for periodic functions. -/
theorem IsLineCore.exists_smooth_le {τ : ℝ} (hτ : τ ∈ Ioc 0 s₀) (a b : ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ F ∈ smallPeriodic, smallJet (q.lineWindowNorm a b) q.outerField k (directionalOuterAverage q.S q.Ω τ
      (V (directionalOuterAverage q.S q.Ω τ F))) ≤
        C * q.lineWindowNorm (q.lineCoreLeft - s₀) (q.lineCoreRight + s₀) F :=
  lineSandwich_smooth (per := (· ∈ smallPeriodic)) (av := fun τ => directionalOuterAverage q.S q.Ω τ)
    (fun _ hu => directionalOuterAverage_periodic q.S q.Ω τ hu) hV.periodic
    (fun k => q.exists_lineOuter_smooth_le a b hs₀ k hτ)
    (fun k => q.exists_lineOuter_smooth_le q.lineCoreLeft q.lineCoreRight hs₀ k hτ)
    (hV.order _ _) (fun u => q.lineWindowNorm_le_of_support (hV.support u)) k

/-- Section 5.6, `τ → 0`: for the widths `0 ≤ τ ≤ s₀ ≤ 1` and periodic `F` the difference `Π_τ V Π_τ
F - V F` is `O(τ)` in `L²` over any interval, with a loss of three directional derivatives over the
interval `[x₁, x₂]` enlarged by `s₀`. -/
theorem IsLineCore.exists_sub_le (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc 0 s₀, ∀ F ∈ smallPeriodic,
    q.lineWindowNorm a b (directionalOuterAverage q.S q.Ω τ (V (directionalOuterAverage q.S q.Ω τ F)) -
      V F) ≤ C * τ * smallJet (q.lineWindowNorm (q.lineCoreLeft - s₀) (q.lineCoreRight + s₀))
        q.outerField 3 F :=
  lineSandwich_sub (per := (· ∈ smallPeriodic)) (av := fun τ => directionalOuterAverage q.S q.Ω τ)
    (fun τ _ _ hu => directionalOuterAverage_periodic q.S q.Ω τ hu) hV.periodic
    (q.exists_lineOuter_sub_jet_le a b hs₀ 0)
    (q.exists_lineOuter_jet_le q.lineCoreLeft q.lineCoreRight hs₀ 3)
    (q.exists_lineOuter_sub_jet_le q.lineCoreLeft q.lineCoreRight hs₀ 2)
    (hV.order _ _) (fun u => q.lineWindowNorm_le_of_support (hV.support u))
    fun u => q.lineWindowJet_le_of_support 1 (hV.support u)

end Average

end JoinedParams

end NLW
