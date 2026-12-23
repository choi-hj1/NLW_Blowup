module

public import NLW.Radial.DirectionalLinearNorm
public import NLW.Radial.DirectionalLinearOuterFamily
public import NLW.Radial.DirectionalLinearWidthNorm

import all NLW.Radial.SmallProductRotation
import all NLW.Radial.SmallProductTangential
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The directional outer average in `L²` over an interval

Section 5.4 and Section 5.6. The norms are the `L²` norms with weight one over an interval `[a, b]`
of the outer variable, a period cell of the torus and the sphere. The derivatives are those along
`∂_x`, `∂_Ω = Ω · ∂_Θ` and the scaled rotations. At fixed parameters, for periodic functions and
widths `0 ≤ τ ≤ s₀ ≤ 1`, the average over `[a, b]` is bounded by the function over `[a - s₀, b +
s₀]` in the norms of all orders, uniformly in `τ`; it differs from the function by `O(τ)` with a
loss of one derivative; and for each fixed `τ > 0` all its derivatives are bounded by the function
itself.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Param" => ℝ × (ℝ × Space)

/-- The periods in the two torus variables of the outer functions. -/
@[expose] def lineOuterPeriods : Set Outer := Set.range smallTorusUnit

theorem linePeriods_outer {u : Smooth} : LinePeriods lineOuterPeriods u ↔ u ∈ smallPeriodic := by
  constructor
  · exact fun h i z => h _ ⟨i, rfl⟩ z
  · rintro h - ⟨i, rfl⟩ z
    exact h i z

section Shift

private theorem lintegral_radial_shift (S : ℝ) {a b a' b' c : ℝ} (ha : a' ≤ a + c) (hb : b + c ≤ b')
    {φ : Outer → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z in Set.Icc a b ×ˢ Set.univ, φ (z.1 + c, z.2) ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤
      ∫⁻ z in Set.Icc a' b' ×ˢ Set.univ, φ z ∂(volume : Measure ℝ).prod (smallCellMeasure S) := by
  have hm : Measurable fun z : Outer => φ (z.1 + c, z.2) :=
    hφ.comp ((measurable_fst.add_const c).prodMk measurable_snd)
  rw [setLIntegral_outer S a b hm, setLIntegral_outer S a' b' hφ]
  let G : ℝ → ℝ≥0∞ := fun t => ∫⁻ r in Set.Icc (0 : ℝ) 1, ∫⁻ s in Set.Icc (0 : ℝ) 1,
    ∫⁻ v, φ (t, (r, s), v) ∂smallSphereMeasure S
  change ∫⁻ t in Set.Icc a b, G (t + c) ≤ ∫⁻ t in Set.Icc a' b', G t
  have h : ∫⁻ t in Set.Icc a b, G (t + c) = ∫⁻ t in Set.Icc (a + c) (b + c), G t := by
    rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_add_right_eq_self ((Set.Icc (a + c) (b + c)).indicator G) c]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Set.Icc a b
    · have h₁ : t + c ∈ Set.Icc (a + c) (b + c) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem h₁]
    · have h₁ : t + c ∉ Set.Icc (a + c) (b + c) := fun h => ht
        ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem h₁]
  rw [h]
  exact lintegral_mono_set (Set.Icc_subset_Icc ha hb)

/-- For fixed parameters the integral over `[a, b]` of a periodic function at the points of the family is
at most the integral of the function over a larger interval. -/
private theorem lintegral_family_le {S : ℝ} (Ω : ℝ × ℝ) {a b s₀ s : ℝ} (hs : s ∈ Set.Icc 0 s₀)
    {p : Param} (hp : p ∈ lineOuterParameters) {φ : Outer → ℝ≥0∞} (hφ : Measurable φ)
    (hper : ∀ e ∈ lineOuterPeriods, ∀ z, φ (z + e) = φ z) :
    ∫⁻ z in Set.Icc a b ×ˢ Set.univ, φ (lineOuterFamily S Ω (p, (s, z)))
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) ≤
      ∫⁻ z in Set.Icc (a - s₀) (b + s₀) ×ˢ Set.univ, φ z
        ∂(volume : Measure ℝ).prod (smallCellMeasure S) := by
  have hp₁ : |s * p.1| ≤ s₀ := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_right hs.1 (abs_le.2 hp.1)).trans hs.2
  obtain ⟨h₁, h₂⟩ := abs_le.1 hp₁
  let φ₁ : Outer → ℝ≥0∞ := fun z => φ (z.1 + s * p.1, z.2)
  have hm₁ : Measurable φ₁ := hφ.comp ((measurable_fst.add_const _).prodMk measurable_snd)
  have hper₁ (i : Fin 2) (z : Outer) : φ₁ (z + smallTorusUnit i) = φ₁ z := by
    have h := hper _ ⟨i, rfl⟩ (z.1 + s * p.1, z.2)
    have e : (((z + smallTorusUnit i).1 + s * p.1, (z + smallTorusUnit i).2) : Outer) =
        (z.1 + s * p.1, z.2) + smallTorusUnit i := by
      refine Prod.ext ?_ rfl
      change z.1 + 0 + s * p.1 = z.1 + s * p.1 + 0
      ring
    exact (congrArg φ e).trans h
  let φ₂ : Outer → ℝ≥0∞ := fun z => φ₁ (z + (s * p.2.1 * Ω.2) • smallTorusUnit 1)
  have hm₂ : Measurable φ₂ := hm₁.comp (continuous_id.add continuous_const).measurable
  have hper₂ (i : Fin 2) (z : Outer) : φ₂ (z + smallTorusUnit i) = φ₂ z := by
    change φ₁ (z + smallTorusUnit i + _) = φ₁ (z + _)
    rw [add_right_comm, hper₁]
  let φ₃ : Outer → ℝ≥0∞ := fun z => φ₂ (z + (s * p.2.1 * Ω.1) • smallTorusUnit 0)
  have hm₃ : Measurable φ₃ := hm₂.comp (continuous_id.add continuous_const).measurable
  have hfam (z : Outer) : φ (lineOuterFamily S Ω (p, (s, z))) =
      φ₃ (smallOuterRotation (joinedLinearCayley (s / (5 * S)) p.2.2) z) := by
    refine congrArg φ ?_
    rw [smallOuterRotation_apply]
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_)
    · change z.1 + s * p.1 = z.1 + s * p.2.1 * Ω.1 * 0 + s * p.2.1 * Ω.2 * 0 + s * p.1
      ring
    · change z.2.1.1 + s * p.2.1 * Ω.1 = z.2.1.1 + s * p.2.1 * Ω.1 * 1 + s * p.2.1 * Ω.2 * 0
      ring
    · change z.2.1.2 + s * p.2.1 * Ω.2 = z.2.1.2 + s * p.2.1 * Ω.1 * 0 + s * p.2.1 * Ω.2 * 1
      ring
    · change joinedLinearCayley _ p.2.2 z.2.2 = joinedLinearCayley _ p.2.2 z.2.2 +
        (s * p.2.1 * Ω.1) • (0 : Space) + (s * p.2.1 * Ω.2) • (0 : Space)
      rw [smul_zero, smul_zero, add_zero, add_zero]
  calc
    _ = ∫⁻ z in Set.Icc a b ×ˢ Set.univ, φ₃ z ∂(volume : Measure ℝ).prod (smallCellMeasure S) := by
      simp only [hfam]
      exact lintegral_outer_rotation S a b (norm_joinedLinearCayley _ _) hm₃
    _ = ∫⁻ z in Set.Icc a b ×ˢ Set.univ, φ₂ z ∂(volume : Measure ℝ).prod (smallCellMeasure S) :=
      lintegral_torus_shift 0 _ a b hm₂ (hper₂ 0)
    _ = ∫⁻ z in Set.Icc a b ×ˢ Set.univ, φ₁ z ∂(volume : Measure ℝ).prod (smallCellMeasure S) :=
      lintegral_torus_shift 1 _ a b hm₁ (hper₁ 1)
    _ ≤ _ := lintegral_radial_shift S (by linarith) (by linarith) hφ

end Shift

namespace JoinedParams

variable (q : JoinedParams)

/-- The measure with weight one over the interval `[a, b]` of the outer variable. -/
noncomputable abbrev lineWindowMeasure (a b : ℝ) : Measure Outer :=
  joinedOuterMeasure a b (smallCellMeasure q.S) fun z => q.outerWeight none z.2

/-- The `L²` norm with weight one over the interval `[a, b]` of the outer variable. -/
noncomputable abbrev lineWindowNorm (a b : ℝ) : Seminorm ℝ Smooth :=
  smallSeminorm q.S a b (q.continuous_outerWeight none)

theorem lineWindowNorm_outer : q.orderOuter none = q.lineWindowNorm q.left q.right := rfl

theorem lintegral_lineWindowMeasure (a b : ℝ) (φ : Outer → ℝ≥0∞) :
    ∫⁻ z, φ z ∂q.lineWindowMeasure a b =
      ∫⁻ z in Set.Icc a b ×ˢ Set.univ, φ z ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) := by
  have h : (fun z : Outer => ENNReal.ofReal (q.outerWeight none z.2)) = 1 :=
    funext fun _ => ENNReal.ofReal_one
  rw [lineWindowMeasure, joinedOuterMeasure, h, withDensity_one]

theorem lineWindowMeasure_memLp (a b : ℝ) (f : Smooth) :
    MemLp (f : Outer → ℝ) 2 (q.lineWindowMeasure a b) :=
  joinedOuterMeasure_memLp isCompact_smallCellSet (ae_smallCellMeasure q.S)
    ((q.continuous_outerWeight none).comp continuous_snd) f

instance _root_.NLW.DirectionalLinearOuterNorm.isFiniteMeasure (a b : ℝ) :
    IsFiniteMeasure (q.lineWindowMeasure a b) :=
  isFiniteMeasure_joinedOuterMeasure isCompact_smallCellSet (ae_smallCellMeasure q.S)
    ((q.continuous_outerWeight none).comp continuous_snd)

theorem lineWindowMeasure_ae_mem (a b : ℝ) :
    ∀ᵐ z ∂q.lineWindowMeasure a b, z ∈ Set.Icc a b ×ˢ smallCellSet :=
  joinedOuterMeasure_ae_mem (ae_smallCellMeasure q.S)

/-- The family of the directional outer average has the window property, uniformly for the widths
`0 ≤ s ≤ s₀`. -/
theorem lineOuterFamily_window (a b s₀ : ℝ) :
    LineWidthWindow lineOuterPeriods volume (lineOuterFamily q.S q.Ω) lineOuterParameters
      (q.lineWindowMeasure a b) (q.lineWindowMeasure (a - s₀) (b + s₀)) s₀
        ((volume : Measure Param) lineOuterParameters).toReal := by
  intro s hs H hH hper
  have hj : Measurable fun x : Outer × Param => H (lineOuterFamily q.S q.Ω (x.2, (s, x.1))) :=
    hH.comp ((contDiff_lineOuterFamily q.S q.Ω).continuous.comp (continuous_snd.prodMk
      (continuous_const.prodMk continuous_fst))).measurable
  rw [lintegral_lintegral_swap hj.aemeasurable, ENNReal.ofReal_toReal
    isCompact_lineOuterParameters.measure_lt_top.ne, q.lintegral_lineWindowMeasure _ _ H]
  calc
    _ ≤ ∫⁻ _p in lineOuterParameters, ∫⁻ z in Set.Icc (a - s₀) (b + s₀) ×ˢ Set.univ, H z
        ∂(volume : Measure ℝ).prod (smallCellMeasure q.S) := by
      refine setLIntegral_mono' isCompact_lineOuterParameters.measurableSet fun p hp => ?_
      rw [q.lintegral_lineWindowMeasure a b]
      exact lintegral_family_le q.Ω hs hp hH hper
    _ = _ := by rw [setLIntegral_const, mul_comm]

/-- The directional outer average commutes with `∂_x`, `∂_Ω` and the scaled rotations. -/
theorem lineOuter_average_field (j : Option (Option (Fin 3))) (τ : ℝ) (u : Smooth) :
    q.outerField j (directionalOuterAverage q.S q.Ω τ u) =
      directionalOuterAverage q.S q.Ω τ (q.outerField j u) := by
  rcases j with - | - | i
  · exact directionalOuterAverage_radial q.S_pos q.Ω τ u
  · rw [outerField_time_apply, outerField_time_apply, directionalOuterAverage_letter q.S_pos,
      directionalOuterAverage_letter q.S_pos, map_add, map_smul, map_smul]
  · exact directionalOuterAverage_letter q.S_pos q.Ω τ (Sum.inr i) u

theorem outerField_mem_smallPeriodic (j : Option (Option (Fin 3))) {u : Smooth} (hu : u ∈ smallPeriodic) :
    q.outerField j u ∈ smallPeriodic := by
  rcases j with - | - | i
  · exact radial_mem_smallPeriodic hu
  · exact add_mem (smallPeriodic.smul_mem (letter_mem_smallPeriodic q.S (Sum.inl 0) hu) _)
      (smallPeriodic.smul_mem (letter_mem_smallPeriodic q.S (Sum.inl 1) hu) _)
  · exact letter_mem_smallPeriodic q.S (Sum.inr i) hu

section Average

variable (a b : ℝ) {s₀ : ℝ} (hs₀ : s₀ ≤ 1)

include hs₀

/-- Section 5.4: the directional outer average of periodic functions is bounded in the directional
norms of order `k`, uniformly for the widths `0 ≤ τ ≤ s₀ ≤ 1`. -/
theorem exists_lineOuter_jet_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀, ∀ u ∈ smallPeriodic,
    smallJet (q.lineWindowNorm a b) q.outerField k (directionalOuterAverage q.S q.Ω τ u) ≤
      C * smallJet (q.lineWindowNorm (a - s₀) (b + s₀)) q.outerField k u := by
  obtain ⟨κ, hκ, -, hA⟩ := exists_directionalOuterAverage_eq q.S q.Ω
  obtain ⟨C, hC, h⟩ := exists_lineWidth_norm_le (T := lineOuterPeriods) (π := volume)
    (contDiff_lineOuterFamily q.S q.Ω) isCompact_lineOuterParameters (q.lineWindowMeasure_memLp a b)
    (q.lineWindowMeasure_memLp (a - s₀) (b + s₀)) (isCompact_Icc.prod isCompact_smallCellSet)
    (q.lineWindowMeasure_ae_mem a b) ENNReal.toReal_nonneg (q.lineOuterFamily_window a b s₀)
    (n := fun x => κ x.1) (hκ.comp contDiff_fst)
  refine ⟨C, hC, fun τ hτ => ?_⟩
  have hτ₁ : |τ| ≤ 1 := by
    rw [abs_of_nonneg hτ.1]
    exact hτ.2.trans hs₀
  have hzero (u : Smooth) (hu : u ∈ smallPeriodic) :
      q.lineWindowNorm a b (directionalOuterAverage q.S q.Ω τ u) ≤
        C * q.lineWindowNorm (a - s₀) (b + s₀) u := by
    rw [hA τ hτ₁]
    exact h τ hτ u (linePeriods_outer.2 hu)
  induction k with
  | zero => exact hzero
  | succ k ih =>
    intro u hu
    rw [smallJet, smallJet, mul_add, mul_sum]
    refine add_le_add (hzero u hu) (sum_le_sum fun j _ => ?_)
    rw [q.lineOuter_average_field]
    exact ih _ (q.outerField_mem_smallPeriodic j hu)

/-- The limit `τ → 0` in Section 5.6, for the directional outer average: it differs from a periodic
function by `O(τ)` in the directional norm of order `k`, with a loss of one derivative, for the
widths `0 ≤ τ ≤ s₀ ≤ 1`. -/
theorem exists_lineOuter_sub_jet_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀,
    ∀ u ∈ smallPeriodic,
      smallJet (q.lineWindowNorm a b) q.outerField k (directionalOuterAverage q.S q.Ω τ u - u) ≤
        C * τ * smallJet (q.lineWindowNorm (a - s₀) (b + s₀)) q.outerField (k + 1) u := by
  obtain ⟨κ, hκ, -, hA⟩ := exists_directionalOuterAverage_eq q.S q.Ω
  obtain ⟨C, hC, h⟩ := exists_lineWidth_sub_norm_le (T := lineOuterPeriods) (π := volume)
    (contDiff_lineOuterFamily q.S q.Ω) isCompact_lineOuterParameters (q.lineWindowMeasure_memLp a b)
    (q.lineWindowMeasure_memLp (a - s₀) (b + s₀)) (isCompact_Icc.prod isCompact_smallCellSet)
    (q.lineWindowMeasure_ae_mem a b) ENNReal.toReal_nonneg (q.lineOuterFamily_window a b s₀)
    q.lineOuterFamily_width (fun j u hu => linePeriods_outer.2
      (q.outerField_mem_smallPeriodic j (linePeriods_outer.1 hu)))
    (n := fun x => κ x.1) (hκ.comp contDiff_fst)
  have hzero (τ : ℝ) (hτ : τ ∈ Set.Icc 0 s₀) (u : Smooth) (hu : u ∈ smallPeriodic) :
      q.lineWindowNorm a b (directionalOuterAverage q.S q.Ω τ u - u) ≤
        C * τ * smallJet (q.lineWindowNorm (a - s₀) (b + s₀)) q.outerField 1 u := by
    have hτ₁ : |τ| ≤ 1 := by
      rw [abs_of_nonneg hτ.1]
      exact hτ.2.trans hs₀
    have h₀ : directionalOuterAverage q.S q.Ω 0 u = u := by
      rw [directionalOuterAverage_zero]
      rfl
    have h₁ := h τ hτ u (linePeriods_outer.2 hu)
    rwa [← hA τ hτ₁, ← hA 0 (by simp), h₀] at h₁
  induction k with
  | zero => exact ⟨C, hC, hzero⟩
  | succ k ih =>
    obtain ⟨C', hC', h'⟩ := ih
    refine ⟨C + C', add_nonneg hC hC', fun τ hτ u hu => ?_⟩
    rw [add_mul, add_mul]
    refine add_le_add ((hzero τ hτ u hu).trans (mul_le_mul_of_nonneg_left
      (smallJet_mono _ _ (by omega) u) (mul_nonneg hC hτ.1))) ?_
    have h₁ (j : Option (Option (Fin 3))) : smallJet (q.lineWindowNorm a b) q.outerField k
        (q.outerField j (directionalOuterAverage q.S q.Ω τ u - u)) ≤ C' * τ *
          smallJet (q.lineWindowNorm (a - s₀) (b + s₀)) q.outerField (k + 1) (q.outerField j u) := by
      rw [map_sub, q.lineOuter_average_field]
      exact h' τ hτ _ (q.outerField_mem_smallPeriodic j hu)
    refine (sum_le_sum fun j _ => h₁ j).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (apply_nonneg _ _)) (mul_nonneg hC' hτ.1)

/-- Section 5.4, regularization, for the directional outer average: for a fixed width `0 < τ ≤ s₀ ≤
1` its directional derivatives of order at most `k` are bounded in `L²` by the function, if this is
periodic. -/
theorem exists_lineOuter_smooth_le (k : ℕ) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 s₀) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ smallPeriodic,
      smallJet (q.lineWindowNorm a b) q.outerField k (directionalOuterAverage q.S q.Ω τ u) ≤
        C * q.lineWindowNorm (a - s₀) (b + s₀) u := by
  obtain ⟨κ, hκ, hκK, hA⟩ := exists_directionalOuterAverage_eq q.S q.Ω
  have hτ₁ : |τ| ≤ 1 := by
    rw [abs_of_pos hτ.1]
    exact hτ.2.trans hs₀
  have h₂ : (volume : Measure (ℝ × Space)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h₃ : (volume : Measure Param).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hin : ContDiff ℝ ∞ fun x : Param × Outer => ((x.1, (τ, x.2)) : Param × (ℝ × Outer)) :=
    contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  obtain ⟨C, hC, h⟩ := exists_lineKernel_jet_le (T := lineOuterPeriods) (π := volume)
    (q.lineWindowMeasure_memLp a b) (q.lineWindowMeasure_memLp (a - s₀) (b + s₀))
    (isCompact_Icc.prod isCompact_smallCellSet) (q.lineWindowMeasure_ae_mem a b)
    ((contDiff_lineOuterFamily q.S q.Ω).comp hin) isCompact_lineOuterParameters
    ENNReal.toReal_nonneg (q.lineOuterFamily_window a b s₀ τ ⟨hτ.1.le, hτ.2⟩)
    (q.lineOuterFamily_lift hτ.1.ne') k (m := fun x => κ x.1) (hκ.comp contDiff_fst)
    fun p hp _ => hκK p hp
  refine ⟨C, hC, fun u hu => ?_⟩
  rw [hA τ hτ₁]
  exact h u (linePeriods_outer.2 hu)

end Average

end JoinedParams

end NLW
