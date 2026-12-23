module

public import NLW.Acoustic.OuterChartDataMatches

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Functions near the initial section as functions on the whole chart

Section 4.3: the comparison functions are defined for `r` near `R₀` and slow positions in the chart.
They are multiplied by cutoffs in `r` and in the slow position, which are one near the points used.
The coefficient `Γ` is extended to a positive function with the same upper bound.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {P : Type*} {Y₂ Y₁ Y : P → Set (ℝ × ℝ)} {χ₂ : P → ℝ × ℝ → ℝ}

/-- A smooth cutoff in `r` which is one for `|r - R| < 1 / 2` and vanishes near every
`r` with `|r - R| ≥ 1`. -/
theorem exists_outerChartRadialCutoff (R : ℝ) : ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧
    (∀ r ∈ Ioo (R - 1 / 2) (R + 1 / 2), φ r = 1) ∧
      ∀ r ∉ Ioo (R - 1) (R + 1), φ =ᶠ[𝓝 r] fun _ ↦ 0 := by
  let φ : ContDiffBump R := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  refine ⟨φ, φ.contDiff, fun r hr ↦ φ.one_of_mem_closedBall ?_, fun r hr ↦ ?_⟩
  · rw [Metric.mem_closedBall, Real.dist_eq]
    change |r - R| ≤ 1 / 2
    exact abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  · refine notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hr ?_
    rw [φ.tsupport_eq, Metric.mem_closedBall, Real.dist_eq] at h
    have h₁ := abs_le.mp h
    change -(3 / 4) ≤ r - R ∧ r - R ≤ 3 / 4 at h₁
    exact ⟨by linarith [h₁.1], by linarith [h₁.2]⟩

/-- The function `F` of `r = s / ε²` near `R`, cut off in `r` and in the slow position,
as a function on the chart. -/
@[expose] noncomputable def outerChartCollar (φ : ℝ → ℝ) (c : ℝ × ℝ → ℝ) (e : ℝ)
    (F : OuterChartPoint → ℝ) (q : OuterChartPoint) : ℝ :=
  φ (q.1 / e ^ 2) * c q.2.1 * F (q.1 / e ^ 2, q.2)

/-- The chart points with `|s / ε² - R| < 1 / 2` over a set of slow positions. -/
@[expose] def outerChartCollarSet (R e : ℝ) (Y : Set (ℝ × ℝ)) : Set OuterChartPoint :=
  {q | q.1 / e ^ 2 ∈ Ioo (R - 1 / 2) (R + 1 / 2) ∧ q.2.1 ∈ Y}

theorem isOpen_outerChartCollarSet (R e : ℝ) {Y : Set (ℝ × ℝ)} (hY : IsOpen Y) :
    IsOpen (outerChartCollarSet R e Y) :=
  (isOpen_Ioo.preimage (continuous_fst.div_const _)).inter (hY.preimage continuous_snd.fst)

section

variable (h : OuterChartCutoffs Y₂ Y₁ χ₂) {R : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
  (hφ₁ : ∀ r ∈ Ioo (R - 1 / 2) (R + 1 / 2), φ r = 1)
  (hφ₀ : ∀ r ∉ Ioo (R - 1) (R + 1), φ =ᶠ[𝓝 r] fun _ ↦ 0)
include h

include hφ₁ in
theorem outerChartCollar_eq (i : P) (e : ℝ) (F : OuterChartPoint → ℝ) :
    EqOn (outerChartCollar φ (χ₂ i) e F) (fun q ↦ F (q.1 / e ^ 2, q.2))
      (outerChartCollarSet R e (Y₂ i)) := fun q hq ↦ by
  unfold outerChartCollar
  rw [hφ₁ _ hq.1, h.eq_one i _ hq.2, one_mul, one_mul]

include hφ hφ₀ in
theorem contDiff_outerChartCollar (i : P) (e : ℝ) {F : OuterChartPoint → ℝ}
    (hY₁ : IsOpen (Y₁ i)) (hF : ContDiffOn ℝ ∞ F (outerChartBand R (Y₁ i))) :
    ContDiff ℝ ∞ (outerChartCollar φ (χ₂ i) e F) := by
  have hm : ContDiff ℝ ∞ fun q : OuterChartPoint ↦ ((q.1 / e ^ 2, q.2) : OuterChartPoint) :=
    (contDiff_fst.div_const _).prodMk contDiff_snd
  refine contDiff_iff_contDiffAt.mpr fun q ↦ ?_
  by_cases h₁ : q.1 / e ^ 2 ∈ Ioo (R - 1) (R + 1)
  · by_cases h₂ : q.2.1 ∈ Y₁ i
    · have h₃ : ContDiffAt ℝ ∞ (fun q : OuterChartPoint ↦ F (q.1 / e ^ 2, q.2)) q :=
        ContDiffAt.comp (g := F) q
          (hF.contDiffAt ((isOpen_outerChartBand hY₁).mem_nhds ⟨h₁, h₂⟩)) hm.contDiffAt
      exact ((hφ.comp (contDiff_fst.div_const _)).contDiffAt.mul
        ((h.smooth i).comp contDiff_snd.fst).contDiffAt).mul h₃
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.fst.continuousAt.eventually (h.eq_zero i _ h₂)] with z hz
      unfold outerChartCollar
      rw [hz, mul_zero, zero_mul]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hc : Continuous fun q : OuterChartPoint ↦ q.1 / e ^ 2 := continuous_fst.div_const _
    filter_upwards [hc.continuousAt.eventually (hφ₀ _ h₁)] with z hz
    unfold outerChartCollar
    rw [hz, zero_mul, zero_mul]

end

/-- The coefficient `Γ` over the sets `Y i`: bounded with all derivatives and between
two positive constants. The bounds are uniform over the family. -/
structure OuterChartDensity (Y : P → Set (ℝ × ℝ)) (Γ : P → ℝ × ℝ → ℝ) (γ₀ Γmax : ℝ) : Prop where
  pos : 0 < γ₀
  bounded : ∀ n, OuterChartJetBounded n Y Y Γ
  mem : ∀ i, ∀ y ∈ Y i, Γ i y ∈ Icc γ₀ Γmax

/-- The positive extension of `Γ`. -/
@[expose] def outerChartExtendedDensity (γ₀ : ℝ) (χ₂ Γ : P → ℝ × ℝ → ℝ) (i : P)
    (z : InwardTraceParameters) : ℝ := γ₀ + outerChartCut (χ₂ i) (fun z ↦ Γ i z.1 - γ₀) z

namespace OuterChartDensity

variable {Γ : P → ℝ × ℝ → ℝ} {γ₀ Γmax : ℝ} (hΓ : OuterChartDensity Y₁ Γ γ₀ Γmax)
  (h : OuterChartCutoffs Y₂ Y₁ χ₂) (hY₁ : ∀ i, IsOpen (Y₁ i))
include hΓ h hY₁

omit h in
private theorem shifted : OuterChartSlabBounded Y₁ fun i z ↦ Γ i z.1 - γ₀ := fun n ↦ by
  have ho (i : P) := isOpen_outerChartSlab (hY₁ i)
  have hs (i : P) : outerChartSlab (Y₁ i) ⊆ outerChartSlab (Y₁ i) := subset_rfl
  have h₁ := (hΓ.bounded n).comp_slope (OuterChartJetSlope.linear (fun _ : P ↦
    ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) fun _ ↦ le_rfl) hY₁ (fun _ ↦ subset_rfl) ho hs
      (fun _ _ hz ↦ hz) fun _ _ hz ↦ hz
  exact (h₁.add (OuterChartJetBounded.const (c := fun _ ↦ -γ₀) fun _ ↦ le_rfl) ho hs).congr
    ho hs fun i z _ ↦ sub_eq_add_neg _ _

theorem extended_smooth (i : P) : ContDiff ℝ ∞ (outerChartExtendedDensity γ₀ χ₂ Γ i) :=
  contDiff_const.add (h.contDiff_cut hY₁ i ((hΓ.shifted hY₁ 0).1 i))

omit hΓ hY₁ in
theorem extended_eq (i : P) {z : InwardTraceParameters} (hz : z.1 ∈ Y₂ i) :
    outerChartExtendedDensity γ₀ χ₂ Γ i z = Γ i z.1 := by
  unfold outerChartExtendedDensity
  rw [h.cut_eq i _ hz, add_sub_cancel]

omit hY₁ in
/-- The extension stays between the bounds when the cutoffs have values in `[0, 1]`. -/
theorem extended_mem (hle : γ₀ ≤ Γmax) (h₀ : ∀ i y, χ₂ i y ∈ Icc (0 : ℝ) 1) (i : P)
    (z : InwardTraceParameters) : outerChartExtendedDensity γ₀ χ₂ Γ i z ∈ Icc γ₀ Γmax := by
  unfold outerChartExtendedDensity outerChartCut
  by_cases hz : z.1 ∈ Y₁ i
  · have h₁ := hΓ.mem i _ hz
    have h₂ := h₀ i z.1
    have h₃ : 0 ≤ Γ i z.1 - γ₀ := sub_nonneg.mpr h₁.1
    refine ⟨by nlinarith [mul_nonneg h₂.1 h₃], ?_⟩
    have := mul_le_of_le_one_left h₃ h₂.2
    linarith [h₁.2]
  · rw [(h.eq_zero i _ hz).eq_of_nhds, zero_mul, add_zero]
    exact ⟨le_rfl, hle⟩

theorem extended_jets (k : ℕ) (hk : 1 ≤ k) :
    ∃ C, ∀ i z, ‖iteratedFDeriv ℝ k (outerChartExtendedDensity γ₀ χ₂ Γ i) z‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.cut_bounded hY₁ (hΓ.shifted hY₁) k
  refine ⟨C, fun i z ↦ ?_⟩
  have h₁ := fun_iteratedFDeriv_add_apply (i := k) (x := z)
    (contDiff_const (c := γ₀)).contDiffAt ((h.contDiff_cut hY₁ i
      ((hΓ.shifted hY₁ 0).1 i)).contDiffAt.of_le (show (k : ℕ∞ω) ≤ ∞ by simp))
  change ‖iteratedFDeriv ℝ k (fun z ↦ γ₀ + outerChartCut (χ₂ i) (fun z ↦ Γ i z.1 - γ₀) z) z‖ ≤ C
  rw [h₁, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add]
  exact hC i z

end OuterChartDensity

end NLW
