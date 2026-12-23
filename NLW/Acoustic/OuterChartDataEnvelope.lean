module

public import NLW.Acoustic.OuterChartDataWave
public import NLW.Angular.OutgoingTrace

import NLW.Angular.OutgoingParticularExpansion
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform bounds for the incident amplitudes over all envelopes

Section 3.3, Lemma 3.7, and Section 4.1, (4.6). This file defines the families of envelopes `0 ≤ χ_p
≤ 1` with common derivative bounds and proves bounds for the incident amplitudes, including their
values at the moved points, uniformly over such a family. The family may run over the charts of all
scales; one chart is bounded at a time and no sum over charts occurs. The bounds for the waves and
their primitives are in `OuterChartDataFamily`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n : ℕ}

/-- A family of envelopes on the charts with common derivative bounds. In the application the family
consists of the envelopes of all charts at all scales; Lemma 3.7 bounds all fixed derivatives
independently of `ε`, `Λ`, `N`. -/
structure OuterChartEnvelopes (lam : P → ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (lam i)
  range : ∀ i y, lam i y ∈ Icc (0 : ℝ) 1
  jets : ∀ m : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ m (lam i) y‖ ≤ C

/-- The radii and the slow and angular variables of a pair of waves. -/
@[expose] def outerChartPairDomain : Set OutgoingPairPoint := {p | p.1 ∈ Ioo (-1 : ℝ) 1}

theorem isOpen_outerChartPairDomain : IsOpen outerChartPairDomain :=
  isOpen_Ioo.preimage continuous_fst

/-- One smooth map has bounded derivatives on a compact set. -/
theorem OuterChartJetSlope.of_compact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V K : Set E} (hV : IsOpen V) (hK : IsCompact K)
    (hKV : K ⊆ V) {g : E → F} (hg : ContDiffOn ℝ ∞ g V) (n : ℕ) :
    OuterChartJetSlope n (fun _ : P ↦ V) (fun _ ↦ K) fun _ ↦ g := by
  have h (m : ℕ) : ∃ C, ∀ e ∈ K, ‖iteratedFDeriv ℝ m g e‖ ≤ C := by
    refine hK.exists_bound_of_continuousOn fun e he ↦ ?_
    exact (((hg.contDiffAt (hV.mem_nhds (hKV he))).differentiableAt_iteratedFDeriv
      (by exact_mod_cast WithTop.coe_lt_top m)).continuousAt).continuousWithinAt
  choose C hC using h
  refine ⟨fun _ ↦ hg, ∑ m ∈ Finset.range (n + 1), |C m|, fun m _ hm _ e he ↦ ?_⟩
  exact ((hC m e he).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun m ↦ |C m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))

/-- Restriction to smaller sets. -/
theorem OuterChartJetSlope.mono_set {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V K V' K' : P → Set E} {h : P → E → F}
    (hh : OuterChartJetSlope n V K h) (hV : ∀ i, V' i ⊆ V i) (hK : ∀ i, K' i ⊆ K i) : OuterChartJetSlope n V' K' h :=
  ⟨fun i ↦ (hh.1 i).mono (hV i), hh.2.imp fun _ hC m h₁ hm i e he ↦ hC m h₁ hm i e (hK i he)⟩

theorem OuterChartJetBounded.mono_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V K V' K' : P → Set E} {g : P → E → ℝ}
    (hh : OuterChartJetBounded n V K g) (hV : ∀ i, V' i ⊆ V i) (hK : ∀ i, K' i ⊆ K i) :
    OuterChartJetBounded n V' K' g :=
  ⟨fun i ↦ (hh.1 i).mono (hV i), hh.2.imp fun _ hC m hm i e he ↦ hC m hm i e (hK i he)⟩

section Foot

variable {ν : ℝ} {k : ℝ × ℝ} {lam : P → ℝ × ℝ → ℝ} {N : ℕ} {Λ : ℝ}

theorem outerChart_contDiff_incidentAmplitude {l : ℝ × ℝ → ℝ} (hl : ContDiff ℝ ∞ l) :
    ContDiff ℝ ∞ (incidentAmplitude N Λ l) := (contDiff_const.mul hl).div_const _

private theorem amplitude_slope (h : OuterChartEnvelopes lam) :
    OuterChartJetSlope n (fun _ : P ↦ univ) (fun _ ↦ univ) fun i ↦ incidentAmplitude N Λ (lam i) := by
  have h₁ : OuterChartJetSlope n (fun _ : P ↦ (univ : Set (ℝ × ℝ))) (fun _ ↦ univ) lam := by
    choose C hC using h.jets
    refine ⟨fun i ↦ (h.smooth i).contDiffOn, ∑ m ∈ Finset.range (n + 1), |C m|,
      fun m _ hm i e _ ↦ ((hC m i e).trans (le_abs_self _)).trans ?_⟩
    exact Finset.single_le_sum (f := fun m ↦ |C m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))
  have h₂ := h₁.clm (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl)
    (fun _ ↦ (245760 / (Λ ^ 2 * (N : ℝ))) • ContinuousLinearMap.id ℝ ℝ) fun _ ↦ le_rfl
  refine h₂.congr (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) fun i y _ ↦ ?_
  change 245760 * lam i y / _ = 245760 / _ * lam i y
  ring

/-- The amplitudes at the moved points have uniformly bounded derivatives. -/
theorem jetSlope_outerChartFoot (h : OuterChartEnvelopes lam) (hν : 0 < ν) :
    OuterChartJetSlope n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain) fun i p ↦
      outerChartFoot ν k (incidentAmplitude N Λ (lam i)) p.1 p.2.1 := by
  have hk : 0 ≤ planarNormSq k := by unfold planarNormSq; positivity
  have ho := isOpen_outerChartPairDomain
  have hb : Icc (-1 : ℝ) 1 ⊆ outerChartBranch ν (planarNormSq k) := fun t ht ↦ mem_outerChartBranch hk ht.2
  have hX := (OuterChartJetSlope.of_compact (P := P) (isOpen_outerChartBranch ν _) isCompact_Icc hb
    (contDiffOn_outerChartTranslation (k := k) hν) n)
  have h₁ : OuterChartJetSlope n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain)
      fun _ p ↦ ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ × ℝ) p :=
    OuterChartJetSlope.linear (fun _ ↦ _) (fun _ ↦ le_rfl)
  have h₂ := (hX.comp h₁ (fun _ ↦ isOpen_outerChartBranch ν _) (fun _ ↦ hb) (fun _ ↦ ho)
    (fun _ ↦ subset_rfl) (fun _ p hp ↦ hb (Ioo_subset_Icc_self hp))
    (fun _ p hp ↦ Ioo_subset_Icc_self hp)).clm (fun _ ↦ ho) (fun _ ↦ subset_rfl)
    (fun _ ↦ -ContinuousLinearMap.id ℝ (ℝ × ℝ)) (fun _ ↦ le_rfl)
  have h₃ : OuterChartJetSlope n (fun _ : P ↦ outerChartPairDomain) (fun _ ↦ outerChartPairDomain)
      fun _ p ↦ ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ × ℝ))) p :=
    OuterChartJetSlope.linear (fun _ ↦ _) (fun _ ↦ le_rfl)
  have h₄ := h₃.add h₂ (fun _ ↦ ho) (fun _ ↦ subset_rfl)
  refine ((amplitude_slope (N := N) (Λ := Λ) h).comp h₄ (fun _ ↦ isOpen_univ)
    (fun _ ↦ subset_rfl) (fun _ ↦ ho) (fun _ ↦ subset_rfl) (fun _ ↦ mapsTo_univ _ _)
    (fun _ ↦ mapsTo_univ _ _)).congr (fun _ ↦ ho) (fun _ ↦ subset_rfl) fun i p _ ↦ ?_
  change incidentAmplitude N Λ (lam i) _ = incidentAmplitude N Λ (lam i) _
  congr 1

theorem outerChart_incidentAmplitude_mem (h : OuterChartEnvelopes lam) (hN : 0 < N) (hΛ : 0 < Λ) (i : P)
    (y : ℝ × ℝ) : incidentAmplitude N Λ (lam i) y ∈ Icc 0 (245760 / (Λ ^ 2 * (N : ℝ))) := by
  have hd : 0 < Λ ^ 2 * (N : ℝ) := mul_pos (pow_pos hΛ 2) (Nat.cast_pos.mpr hN)
  have := h.range i y
  refine ⟨div_nonneg (mul_nonneg (by norm_num) this.1) hd.le,
    div_le_div_of_nonneg_right ?_ hd.le⟩
  exact mul_le_of_le_one_right (by norm_num) this.2

end Foot

end NLW
