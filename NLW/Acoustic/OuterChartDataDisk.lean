module

public import NLW.Acoustic.OuterChartDataRefTrace
public import NLW.Acoustic.OuterChartDataEnvelope

import NLW.Angular.InwardSignMean
import NLW.Angular.InwardSignedTilt
import NLW.Angular.Mean
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Localization in the slow position

Section 4.3: the solutions are constructed on large charts, while the outgoing profiles are defined
for all slow positions. The data of a chart are multiplied by a cutoff in the slow position, equal
to one on the part of the chart which is used. The derivatives of the cutoffs are bounded uniformly
over the family.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {P : Type*} {n : ℕ} {Y Y' : P → Set (ℝ × ℝ)} {χ : P → ℝ × ℝ → ℝ}

/-- Cutoffs in the slow position which are one on `Y i` and vanish near the
complement of `Y' i`, with uniformly bounded derivatives of every order. -/
structure OuterChartCutoffs (Y Y' : P → Set (ℝ × ℝ)) (χ : P → ℝ × ℝ → ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (χ i)
  jets : ∀ m : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ m (χ i) y‖ ≤ C
  eq_one : ∀ i, ∀ y ∈ Y i, χ i y = 1
  eq_zero : ∀ i, ∀ y ∉ Y' i, χ i =ᶠ[𝓝 y] fun _ ↦ 0

/-- The points with slow position in a given set. -/
@[expose] def outerChartSlab (Y : Set (ℝ × ℝ)) : Set InwardTraceParameters := {z | z.1 ∈ Y}

theorem isOpen_outerChartSlab {Y : Set (ℝ × ℝ)} (hY : IsOpen Y) : IsOpen (outerChartSlab Y) :=
  hY.preimage continuous_fst

/-- Derivatives bounded in every order on the slabs over `Y i`. -/
@[expose] def OuterChartSlabBounded (Y : P → Set (ℝ × ℝ)) (f : P → InwardTraceParameters → ℝ) :
    Prop := ∀ n, OuterChartJetBounded n (fun i ↦ outerChartSlab (Y i))
      (fun i ↦ outerChartSlab (Y i)) f

/-- The extension by zero of a function on a slab after multiplication by the cutoff. -/
@[expose] def outerChartCut (χ : ℝ × ℝ → ℝ) (f : InwardTraceParameters → ℝ)
    (z : InwardTraceParameters) : ℝ := χ z.1 * f z

namespace OuterChartCutoffs

variable (h : OuterChartCutoffs Y Y' χ) (hY : ∀ i, IsOpen (Y' i))
  {f : P → InwardTraceParameters → ℝ}
include h

theorem cut_eq (i : P) (f : InwardTraceParameters → ℝ) {z : InwardTraceParameters}
    (hz : z.1 ∈ Y i) : outerChartCut (χ i) f z = f z := by
  rw [outerChartCut, h.eq_one i _ hz, one_mul]

private theorem cut_zero (i : P) (f : InwardTraceParameters → ℝ) {z : InwardTraceParameters}
    (hz : z.1 ∉ Y' i) : outerChartCut (χ i) f =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [continuous_fst.continuousAt.eventually (h.eq_zero i _ hz)] with q hq
  rw [outerChartCut, hq, zero_mul]

include hY

/-- The cut functions are smooth for all slow positions. -/
theorem contDiff_cut (i : P) {f : InwardTraceParameters → ℝ}
    (hf : ContDiffOn ℝ ∞ f (outerChartSlab (Y' i))) : ContDiff ℝ ∞ (outerChartCut (χ i) f) := by
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : z.1 ∈ Y' i
  · exact ((h.smooth i).comp contDiff_fst).contDiffAt.mul
      (hf.contDiffAt ((isOpen_outerChartSlab (hY i)).mem_nhds hz))
  · exact contDiffAt_const.congr_of_eventuallyEq (h.cut_zero i f hz)

/-- The cut functions have bounded derivatives for all slow positions. -/
theorem cut_bounded (hf : OuterChartSlabBounded Y' f) (m : ℕ) :
    ∃ C, ∀ i z, ‖iteratedFDeriv ℝ m (outerChartCut (χ i) (f i)) z‖ ≤ C := by
  have ho (i : P) := isOpen_outerChartSlab (hY i)
  have h₁ : OuterChartJetBounded m (fun i ↦ outerChartSlab (Y' i)) (fun i ↦ outerChartSlab (Y' i))
      fun i z ↦ χ i z.1 := by
    have h₂ : OuterChartJetBounded m (fun _ : P ↦ (univ : Set (ℝ × ℝ))) (fun _ ↦ univ) χ := by
      choose C hC using h.jets
      exact ⟨fun i ↦ (h.smooth i).contDiffOn, ∑ j ∈ Finset.range (m + 1), |C j|,
        fun j hj i y _ ↦ ((hC j i y).trans (le_abs_self _)).trans (Finset.single_le_sum
          (f := fun j ↦ |C j|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))⟩
    exact h₂.comp_slope (OuterChartJetSlope.linear (fun _ : P ↦
      ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) fun _ ↦ le_rfl) (fun _ ↦ isOpen_univ)
        (fun _ ↦ subset_rfl) ho (fun _ ↦ subset_rfl) (fun _ ↦ mapsTo_univ _ _)
          fun _ ↦ mapsTo_univ _ _
  obtain ⟨C, hC⟩ := (h₁.mul (hf m) ho fun _ ↦ subset_rfl).2
  refine ⟨max C 0, fun i z ↦ ?_⟩
  by_cases hz : z.1 ∈ Y' i
  · exact (hC m le_rfl i z hz).trans (le_max_left _ _)
  · rw [((h.cut_zero i (f i) hz).iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_fun_zero]
    exact norm_zero.le.trans (le_max_right _ _)

omit h hY in
theorem cut_periodic (c : ℝ × ℝ → ℝ) {Y : Set (ℝ × ℝ)} {f : InwardTraceParameters → ℝ}
    (hc : ∀ y ∉ Y, c y = 0)
    (h₁ : ∀ y ∈ Y, ∀ t, Function.Periodic (fun s ↦ f (y, (s, t))) (2 * Real.pi))
    (h₂ : ∀ y ∈ Y, ∀ s, Function.Periodic (fun t ↦ f (y, (s, t))) (2 * Real.pi)) :
    OuterChartAnglePeriodic (outerChartCut c f) := by
  constructor
  · intro y t s
    unfold outerChartCut
    dsimp only
    by_cases hy : y ∈ Y
    · exact congrArg (c y * ·) (h₁ y hy t s)
    · rw [hc y hy, zero_mul, zero_mul]
  · intro y s t
    unfold outerChartCut
    dsimp only
    by_cases hy : y ∈ Y
    · exact congrArg (c y * ·) (h₂ y hy s t)
    · rw [hc y hy, zero_mul, zero_mul]

end OuterChartCutoffs

/-- Composition with an affine map whose linear part has norm at most one. -/
theorem outerChart_norm_iteratedFDeriv_affine_le {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (b : F) (m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (fun y ↦ f (L y + b)) x‖ ≤ ‖iteratedFDeriv ℝ m f (L x + b)‖ := by
  have h := L.iteratedFDeriv_comp_right (f := fun y ↦ f (y + b))
    (hf.comp (contDiff_id.add contDiff_const)) x (show (m : ℕ∞ω) ≤ ∞ by simp)
  change ‖iteratedFDeriv ℝ m ((fun y ↦ f (y + b)) ∘ L) x‖ ≤ _
  rw [h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, iteratedFDeriv_comp_add_right]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

section Mean

variable {f : P → InwardTraceParameters → ℝ}

theorem contDiff_outerChartAngleMean {f : InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (outerChartAngleMean f) :=
  contDiff_inward_angularMean (f := fun q ↦ f (q.2, q.1)) (hf.comp (by fun_prop))

/-- The torus means of a family with bounded derivatives have the same bounds. -/
theorem outerChartAngleMean_bounded (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ m : ℕ, ∃ C, ∀ i z, ‖iteratedFDeriv ℝ m (f i) z‖ ≤ C) (m : ℕ) :
    ∃ C, ∀ i y, ‖iteratedFDeriv ℝ m (outerChartAngleMean (f i)) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb m
  refine ⟨C, fun i y ↦ norm_iteratedFDeriv_angularMean_slices_le
    (F := fun q ↦ f i (q.2, q.1)) ((hs i).comp (by fun_prop)) m y fun a b _ _ ↦ ?_⟩
  have h := outerChart_norm_iteratedFDeriv_affine_le (hs i)
    (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) (ContinuousLinearMap.norm_inl_le_one ℝ _ _)
      (0, (a, b)) m y
  have h₀ : (fun y' ↦ f i (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ) y' + (0, (a, b)))) =
      fun y' ↦ f i (y', (a, b)) := by
    funext y'
    simp
  rw [h₀] at h
  exact h.trans (hC i _)

/-- Subtraction of the torus mean gives a family with zero torus mean, bounded
derivatives and the same periodicity. -/
@[expose] noncomputable def outerChartCentered (f : InwardTraceParameters → ℝ)
    (z : InwardTraceParameters) : ℝ := f z - outerChartAngleMean f z.1

theorem contDiff_outerChartCentered {f : InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (outerChartCentered f) :=
  hf.sub ((contDiff_outerChartAngleMean hf).comp contDiff_fst)

theorem outerChartCentered_periodic {f : InwardTraceParameters → ℝ}
    (hf : OuterChartAnglePeriodic f) : OuterChartAnglePeriodic (outerChartCentered f) :=
  ⟨fun y t s ↦ congrArg (· - outerChartAngleMean f y) (hf.first y t s),
    fun y s t ↦ congrArg (· - outerChartAngleMean f y) (hf.second y s t)⟩

theorem outerChartAngleMean_centered {f : InwardTraceParameters → ℝ} (hf : ContDiff ℝ ∞ f)
    (y : ℝ × ℝ) : outerChartAngleMean (outerChartCentered f) y = 0 := by
  have hc : Continuous fun θ ↦ f (y, θ) := hf.continuous.comp (by fun_prop)
  change angularMean (fun θ ↦ f (y, θ) - outerChartAngleMean f y) = 0
  rw [angularMean_sub hc continuous_const, angularMean_const]
  exact sub_self _

theorem outerChartCentered_bounded (hs : ∀ i, ContDiff ℝ ∞ (f i))
    (hb : ∀ m : ℕ, ∃ C, ∀ i z, ‖iteratedFDeriv ℝ m (f i) z‖ ≤ C) (m : ℕ) :
    ∃ C, ∀ i z, ‖iteratedFDeriv ℝ m (outerChartCentered (f i)) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb m
  obtain ⟨D, hD⟩ := outerChartAngleMean_bounded hs hb m
  refine ⟨C + D, fun i z ↦ ?_⟩
  have h₁ := contDiff_outerChartAngleMean (hs i)
  have h₂ := outerChart_norm_iteratedFDeriv_affine_le h₁
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) 
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
        rw [one_mul]
        exact norm_fst_le q) 0 m z
  simp only [add_zero, ContinuousLinearMap.coe_fst'] at h₂
  have h₃ := h₂.trans (hD i z.1)
  have h₄ := fun_iteratedFDeriv_sub_apply (i := m) (x := z)
    ((hs i).contDiffAt.of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
    ((h₁.comp contDiff_fst).contDiffAt.of_le (show (m : ℕ∞ω) ≤ ∞ by simp))
  change ‖iteratedFDeriv ℝ m (fun z ↦ f i z - outerChartAngleMean (f i) z.1) z‖ ≤ _
  exact (congrArg norm h₄).le.trans ((norm_sub_le _ _).trans (add_le_add (hC i z) h₃))

end Mean

end NLW
