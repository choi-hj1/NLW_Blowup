module

public import NLW.Acoustic.OuterChartDataPhi

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing data determined by the inward potential

Section 4.3, (4.15): the mean of the outgoing potential is the mean of the inward potential at `κ =
1`, corrected by `ε³` times a bounded function. On the part of the chart which is used, the
Laplacian of the mean divided by `ε²` is bounded with all derivatives when this holds for the inward
mean, as in (3.26). The data are cut off outside of this part.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ}
  {Y₁ Y : P → Set (ℝ × ℝ)} {χ : P → ℝ × ℝ → ℝ} {m heat : P → ℝ × ℝ → ℝ}
  {f : P → InwardTraceParameters → ℝ}

/-- The slow Laplacian depends only on the germ of the function. -/
theorem outerChartSlowLaplacian_germ {g g' : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (h : g =ᶠ[𝓝 y] g') :
    outerChartSlowLaplacian g y = outerChartSlowLaplacian g' y := by
  unfold outerChartSlowLaplacian
  rw [(h.fderiv).fderiv_eq]

/-- The slow Laplacian is linear. -/
theorem outerChartSlowLaplacian_add_mul {g g' : ℝ × ℝ → ℝ} {y : ℝ × ℝ}
    (hg : ContDiffAt ℝ ∞ g y) (hg' : ContDiff ℝ ∞ g') (c : ℝ) :
    outerChartSlowLaplacian (fun y ↦ g y + c * g' y) y =
      outerChartSlowLaplacian g y + c * outerChartSlowLaplacian g' y := by
  have h₁ : fderiv ℝ (fun y ↦ g y + c * g' y) =ᶠ[𝓝 y]
      fun y ↦ fderiv ℝ g y + c • fderiv ℝ g' y := by
    filter_upwards [(hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)] with q hq
    have h := ((hq.differentiableAt one_ne_zero).hasFDerivAt.add
      ((hg'.differentiable (by simp) q).hasFDerivAt.const_mul c)).fderiv
    exact h
  have hd : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hd' : DifferentiableAt ℝ (fderiv ℝ g') y :=
    (hg'.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero y
  have h₂ := (hd.hasFDerivAt.add (hd'.hasFDerivAt.const_smul c)).fderiv
  unfold outerChartSlowLaplacian
  rw [h₁.fderiv_eq]
  have h₃ : fderiv ℝ (fun y ↦ fderiv ℝ g y + c • fderiv ℝ g' y) y =
      fderiv ℝ (fderiv ℝ g) y + c • fderiv ℝ (fderiv ℝ g') y := h₂
  rw [h₃, Finset.mul_sum, ← Finset.sum_add_distrib]
  rfl

/-- A family with global bounds in every order in the class of bounded jets. -/
theorem outerChart_jetBounded_univ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P → F → ℝ} (hs : ∀ i, ContDiff ℝ ∞ (g i))
    (hb : ∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (g i) y‖ ≤ C) (n : ℕ) :
    OuterChartJetBounded n (fun _ ↦ univ) (fun _ ↦ univ) g := by
  choose C hC using hb
  exact ⟨fun i ↦ (hs i).contDiffOn, ∑ k ∈ Finset.range (n + 1), |C k|, fun k hk i y _ ↦
    ((hC k i y).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun k ↦ |C k|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))⟩

/-- The slow Laplacians of a family with global bounds. -/
theorem outerChartSlowLaplacian_bounded {g : P → ℝ × ℝ → ℝ} (hs : ∀ i, ContDiff ℝ ∞ (g i))
    (hb : ∀ k : ℕ, ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (g i) y‖ ≤ C) (n : ℕ) :
    OuterChartJetBounded n (fun _ ↦ univ) (fun _ ↦ univ)
      fun i ↦ outerChartSlowLaplacian (g i) := by
  have ho (_ : P) : IsOpen (univ : Set (ℝ × ℝ)) := isOpen_univ
  have hu (_ : P) : (univ : Set (ℝ × ℝ)) ⊆ univ := subset_rfl
  refine OuterChartJetBounded.sum Finset.univ (fun k _ ↦ ?_) ho hu
  have h₁ := ((outerChart_jetBounded_univ hs hb (n + 2)).slope.directional ho hu
    (fun _ ↦ (outgoingFlatSlow k).2.1) fun _ ↦ le_rfl)
  refine (h₁.slope.directional ho hu (fun _ ↦ (outgoingFlatSlow k).2.1) fun _ ↦ le_rfl).congr
    ho hu fun i y _ ↦ ?_
  have h₂ : DifferentiableAt ℝ (fderiv ℝ (g i)) y :=
    ((hs i).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero y
  have h₃ := (h₂.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (outgoingFlatSlow k).2.1 y)).fderiv
  dsimp only
  rw [h₃]
  simp

/-- The slow function `heat` represents the Laplacian of the mean divided by `ε²` over the sets `Y
i`, with bounds in every order uniform over the family, as in (3.26). -/
structure OuterChartHeat (ε : P → ℝ) (Y : P → Set (ℝ × ℝ)) (m heat : P → ℝ × ℝ → ℝ) : Prop where
  mean : ∀ i, ContDiffOn ℝ ∞ (m i) (Y i)
  bounded : ∀ n, OuterChartJetBounded n Y Y heat
  laplacian : ∀ i, ∀ y ∈ Y i, (ε i ^ 2)⁻¹ * outerChartSlowLaplacian (m i) y = heat i y

/-- The mean of the cut function whose trace is prescribed. -/
@[expose] noncomputable def outerChartShiftMean (c : ℝ × ℝ → ℝ) (f : InwardTraceParameters → ℝ) :
    ℝ × ℝ → ℝ := outerChartAngleMean (outerChartCut c f)

/-- The outgoing data determined by the inward mean `m`, the function `f` of the
first trace, the constant `ℓ` and the coefficients `c` of the free traces. -/
@[expose] noncomputable def outerChartMatched (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y₁ : P → Set (ℝ × ℝ)) (χ m heat : P → ℝ × ℝ → ℝ) (f : P → InwardTraceParameters → ℝ) (ℓ : ℝ)
    (c : P → Bool → (ℝ × ℝ) → OutgoingLabel → ℂ) (i : P) : OuterChartInput where
  lam := lam i
  mean y := χ i y * m i y + ε i ^ 3 * outerChartShiftMean (χ i) (f i) y
  source := ℓ
  c := c i
  disk := Y₁ i
  bend y := χ i y * heat i y + ε i * outerChartSlowLaplacian (outerChartShiftMean (χ i) (f i)) y

/-- The product of a cutoff and a function on the chart. -/
private theorem cut_smooth (hc : OuterChartCutoffs Y₁ Y χ) (hY : ∀ i, IsOpen (Y i)) (i : P)
    {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Y i)) : ContDiff ℝ ∞ fun y ↦ χ i y * g y := by
  refine contDiff_iff_contDiffAt.mpr fun y ↦ ?_
  by_cases hy : y ∈ Y i
  · exact (hc.smooth i).contDiffAt.mul (hg.contDiffAt ((hY i).mem_nhds hy))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eq_zero i y hy] with q hq
    rw [hq, zero_mul]

private theorem cut_jets (hc : OuterChartCutoffs Y₁ Y χ) (hY : ∀ i, IsOpen (Y i))
    {g : P → ℝ × ℝ → ℝ} (hg : ∀ n, OuterChartJetBounded n Y Y g) (k : ℕ) :
    ∃ C, ∀ i y, ‖iteratedFDeriv ℝ k (fun y ↦ χ i y * g i y) y‖ ≤ C := by
  have h₁ : OuterChartJetBounded k Y Y χ :=
    (outerChart_jetBounded_univ hc.smooth hc.jets k).mono_set (fun _ ↦ subset_univ _)
      fun _ ↦ subset_univ _
  obtain ⟨C, hC⟩ := (h₁.mul (hg k) hY fun _ ↦ subset_rfl).2
  refine ⟨max C 0, fun i y ↦ ?_⟩
  by_cases hy : y ∈ Y i
  · exact (hC k le_rfl i y hy).trans (le_max_left _ _)
  · have h₂ : (fun y ↦ χ i y * g i y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [hc.eq_zero i y hy] with q hq
      rw [hq, zero_mul]
    rw [(h₂.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
    exact norm_zero.le.trans (le_max_right _ _)

/-- The matched outgoing data satisfy the uniform bounds, for all free traces with
uniform bounds. The sets of slow positions which are used are the `Y₁ i`. -/
theorem outerChartMatched_bounds (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (hl : OuterChartEnvelopes lam)
    (hY₁ : ∀ i, IsOpen (Y₁ i)) (hY : ∀ i, IsOpen (Y i)) (hYY : ∀ i, Y₁ i ⊆ Y i)
    (hc : OuterChartCutoffs Y₁ Y χ) (hm : OuterChartHeat ε Y m heat)
    (hf : OuterChartSlabBounded Y f) (ℓ : ℝ) {c : P → Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (ht : ∀ a, OuterChartTraces fun i ↦ c i a) :
    OuterChartInputBounds ε (outerChartMatched ε lam Y₁ χ m heat f ℓ c) := by
  have hs (i : P) : ContDiff ℝ ∞ (outerChartCut (χ i) (f i)) :=
    hc.contDiff_cut hY i ((hf 0).1 i)
  have hM (i : P) : ContDiff ℝ ∞ (outerChartShiftMean (χ i) (f i)) :=
    contDiff_outerChartAngleMean (hs i)
  have hMb : ∀ k : ℕ, ∃ C, ∀ i y,
      ‖iteratedFDeriv ℝ k (outerChartShiftMean (χ i) (f i)) y‖ ≤ C :=
    outerChartAngleMean_bounded hs (hc.cut_bounded hY hf)
  have hD := outerChartSlowLaplacian_bounded hM hMb
  have hDs (i : P) : ContDiff ℝ ∞ (outerChartSlowLaplacian (outerChartShiftMean (χ i) (f i))) :=
    contDiffOn_univ.mp ((hD 0).1 i)
  have hh (i : P) : ContDiff ℝ ∞ fun y ↦ χ i y * heat i y :=
    cut_smooth hc hY i ((hm.bounded 0).1 i)
  refine ⟨hε, hl, fun i ↦ (cut_smooth hc hY i (hm.mean i)).add (contDiff_const.mul (hM i)), hY₁,
    fun i y hy ↦ ?_, fun i ↦ (hh i).add (contDiff_const.mul (hDs i)), fun k ↦ ?_,
      ⟨|ℓ|, fun _ ↦ le_rfl⟩, ht⟩
  · have hε₀ := (hε i).1.ne'
    have h₁ : (fun y ↦ χ i y * m i y) =ᶠ[𝓝 y] m i := by
      filter_upwards [(hY₁ i).mem_nhds hy] with q hq
      rw [hc.eq_one i q hq, one_mul]
    have h₂ := outerChartSlowLaplacian_add_mul (y := y)
      (cut_smooth hc hY i (hm.mean i)).contDiffAt (hM i) (ε i ^ 3)
    change (ε i ^ 2)⁻¹ * outerChartSlowLaplacian (fun y ↦ χ i y * m i y +
      ε i ^ 3 * outerChartShiftMean (χ i) (f i) y) y = χ i y * heat i y + ε i * _
    rw [h₂, outerChartSlowLaplacian_germ h₁, mul_add, hm.laplacian i y (hYY i hy),
      hc.eq_one i y hy, one_mul]
    field_simp
  · obtain ⟨C, hC⟩ := cut_jets hc hY hm.bounded k
    obtain ⟨D, hD'⟩ := (hD k).2
    refine ⟨C + D, fun i y ↦ ?_⟩
    have h₁ := iteratedFDeriv_const_smul_apply' (i := k) (a := ε i) (x := y)
      ((hDs i).contDiffAt.of_le (show (k : ℕ∞ω) ≤ ∞ by simp))
    have h₂ := fun_iteratedFDeriv_add_apply (i := k) (x := y)
      ((hh i).contDiffAt.of_le (show (k : ℕ∞ω) ≤ ∞ by simp))
      (((hDs i).const_smul (ε i)).contDiffAt.of_le (show (k : ℕ∞ω) ≤ ∞ by simp))
    change ‖iteratedFDeriv ℝ k (fun y ↦ χ i y * heat i y +
      ε i • outerChartSlowLaplacian (outerChartShiftMean (χ i) (f i)) y) y‖ ≤ _
    refine (congrArg norm h₂).le.trans ((norm_add_le _ _).trans (add_le_add (hC i y) ?_))
    rw [h₁, norm_smul, Real.norm_of_nonneg (hε i).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hε i).2).trans (hD' k le_rfl i y (mem_univ _))

end NLW
