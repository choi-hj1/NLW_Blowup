module

public import NLW.Acoustic.BaseFamilyOuterBootEstimate
public import NLW.Angular.LocalDiskWeight
public import NLW.Radial.OuterAverage

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The shrinking disks and weights of the outgoing charts

Section 4.4, Domains. The chart is the product of the phase torus and the slow plane, with
derivatives at fixed `Θ` and `y`. The disks shrink by the displacement `d_prop(s)` of (4.22). A
smooth function comparable with `exp (-|y - y_*|)` is used as localization weight.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped BigOperators Topology

/-- The chart variables `(Θ, y)`. -/
abbrev BootPlane := OuterTorus × (ℝ × ℝ)

/-- The coordinate directions: two phases, then two slow variables. -/
abbrev BootLetter := Fin 2 ⊕ Fin 2

/-- Product of the normalized phase measure and Lebesgue measure. -/
@[expose] noncomputable def bootMeasure : Measure BootPlane :=
  outerTorusMeasure.prod (volume : Measure (ℝ × ℝ))

instance instInvariantTorusBoot : outerTorusMeasure.IsAddLeftInvariant :=
  inferInstanceAs (((volume : Measure UnitAddCircle).prod
    (volume : Measure UnitAddCircle)).IsAddLeftInvariant)

instance instInvariantPlaneBoot : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddLeftInvariant)

instance instInvariantBootMeasure : bootMeasure.IsAddLeftInvariant :=
  Measure.prod.instIsAddLeftInvariant (μ := outerTorusMeasure) (ν := (volume : Measure (ℝ × ℝ)))

instance instFiniteOnCompactsBootMeasure : IsFiniteMeasureOnCompacts bootMeasure :=
  inferInstanceAs (IsFiniteMeasureOnCompacts (outerTorusMeasure.prod (volume : Measure (ℝ × ℝ))))

/-- The coordinate curves of the chart. -/
@[expose] noncomputable def bootCurve : BootLetter → ℝ → BootPlane
  | Sum.inl i, r => ((if i = 0 then (r : UnitAddCircle) else 0,
      if i = 0 then 0 else (r : UnitAddCircle)), 0)
  | Sum.inr i, r => (0, (if i = 0 then r else 0, if i = 0 then 0 else r))

theorem continuous_bootCurve (j : BootLetter) : Continuous (bootCurve j) := by
  have hmk : Continuous (fun r : ℝ ↦ (r : UnitAddCircle)) := AddCircle.continuous_mk' 1
  rcases j with i | i <;> fin_cases i
  · exact (hmk.prodMk continuous_const).prodMk continuous_const
  · exact (continuous_const.prodMk hmk).prodMk continuous_const
  · exact continuous_const.prodMk (continuous_id.prodMk continuous_const)
  · exact continuous_const.prodMk (continuous_const.prodMk continuous_id)

theorem bootCurve_zero (j : BootLetter) : bootCurve j 0 = 0 := by
  rcases j with i | i <;> fin_cases i <;> simp [bootCurve]

/-- The coefficients of `ε ∇_ω = 𝒦 + ε ∂_ω` in the coordinate directions. The matrix `k` contains
the constant coefficients of `𝒦`. -/
@[expose] def bootLift (ε : ℝ) (k : Fin 2 → Fin 2 → ℝ) : BootLetter → Fin 2 → ℝ
  | Sum.inl i, v => k i v
  | Sum.inr i, v => if i = v then ε else 0

/-- Slow component of a chart point. -/
@[expose] def bootSlow (y : ℝ × ℝ) (i : Fin 2) : ℝ := if i = 0 then y.1 else y.2

/-- The smooth radius `√(1 + |y - o|²)`. -/
@[expose] noncomputable def bootRadius (o y : ℝ × ℝ) : ℝ := √(1 + planarNormSq (y - o))

theorem one_le_bootRadius (o y : ℝ × ℝ) : 1 ≤ bootRadius o y :=
  Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by unfold planarNormSq; positivity))

theorem continuous_bootRadius (o : ℝ × ℝ) : Continuous (bootRadius o) := by
  unfold bootRadius planarNormSq
  fun_prop

/-- The derivative of the smooth radius in a coordinate direction. -/
@[expose] noncomputable def bootRadiusDeriv (o : ℝ × ℝ) : BootLetter → BootPlane → ℝ
  | Sum.inl _, _ => 0
  | Sum.inr i, x => bootSlow (x.2 - o) i / bootRadius o x.2

theorem continuous_bootRadiusDeriv (o : ℝ × ℝ) (j : BootLetter) :
    Continuous (bootRadiusDeriv o j) := by
  have hr : Continuous fun x : BootPlane ↦ bootRadius o x.2 :=
    (continuous_bootRadius o).comp continuous_snd
  have hn (x : BootPlane) : bootRadius o x.2 ≠ 0 :=
    (zero_lt_one.trans_le (one_le_bootRadius o x.2)).ne'
  rcases j with i | i
  · exact continuous_const
  · fin_cases i
    · exact Continuous.div (f := fun x : BootPlane ↦ (x.2 - o).1) (by fun_prop) hr hn
    · exact Continuous.div (f := fun x : BootPlane ↦ (x.2 - o).2) (by fun_prop) hr hn

/-- The slow components of the gradient have total length at most one. -/
theorem sum_sq_bootRadiusDeriv_le (o : ℝ × ℝ) (x : BootPlane) :
    ∑ i, bootRadiusDeriv o (Sum.inr i) x ^ 2 ≤ 1 := by
  have hr := zero_lt_one.trans_le (one_le_bootRadius o x.2)
  have hsq : bootRadius o x.2 ^ 2 = 1 + planarNormSq (x.2 - o) :=
    Real.sq_sqrt (by unfold planarNormSq; positivity)
  rw [Fin.sum_univ_two]
  simp only [bootRadiusDeriv, bootSlow, div_pow, ← add_div]
  rw [div_le_one (pow_pos hr 2), hsq]
  simp only [planarNormSq, ite_true, one_ne_zero, ite_false]
  exact le_add_of_nonneg_left zero_le_one

theorem abs_bootRadiusDeriv_le (o : ℝ × ℝ) (i : Fin 2) (x : BootPlane) :
    |bootRadiusDeriv o (Sum.inr i) x| ≤ 1 := by
  have h := (Finset.single_le_sum (f := fun i ↦ bootRadiusDeriv o (Sum.inr i) x ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (sum_sq_bootRadiusDeriv_le o x)
  exact (sq_le_one_iff_abs_le_one _).mp h

theorem hasDerivAt_bootRadius (o : ℝ × ℝ) (j : BootLetter) (s : ℝ) (x : BootPlane) :
    HasDerivAt (fun r ↦ bootRadius o (x + bootCurve j r).2)
      (bootRadiusDeriv o j (x + bootCurve j s)) s := by
  rcases j with i | i
  · have h : (fun r ↦ bootRadius o (x + bootCurve (Sum.inl i) r).2) =
        fun _ ↦ bootRadius o x.2 := by
      funext r
      simp only [bootCurve, Prod.snd_add, add_zero]
    rw [h]
    exact hasDerivAt_const s _
  · have hpos (y : ℝ × ℝ) : 1 + planarNormSq (y - o) ≠ 0 := by
      have : 0 ≤ planarNormSq (y - o) := by unfold planarNormSq; positivity
      positivity
    fin_cases i
    · have h₀ := ((((hasDerivAt_id s).const_add x.2.1).sub_const o.1).pow 2).add_const
        ((x.2.2 - o.2) ^ 2)
      have h := (h₀.const_add 1).sqrt (by
        have : 0 ≤ (x.2.1 + s - o.1) ^ 2 + (x.2.2 - o.2) ^ 2 := by positivity
        simp only [id, Pi.pow_apply]
        positivity)
      convert h using 1
      · funext r
        simp [bootRadius, bootCurve, planarNormSq]
      · simp [bootRadiusDeriv, bootSlow, bootRadius, bootCurve, planarNormSq]
        rw [mul_div_mul_left _ _ two_ne_zero]
    · have h₀ := (((hasDerivAt_id s).const_add x.2.2).sub_const o.2).pow 2
      have h := ((h₀.const_add ((x.2.1 - o.1) ^ 2)).const_add 1).sqrt (by
        have : 0 ≤ (x.2.1 - o.1) ^ 2 + (x.2.2 + s - o.2) ^ 2 := by positivity
        simp only [id, Pi.pow_apply]
        positivity)
      convert h using 1
      · funext r
        simp [bootRadius, bootCurve, planarNormSq]
      · simp [bootRadiusDeriv, bootSlow, bootRadius, bootCurve, planarNormSq]
        rw [mul_div_mul_left _ _ two_ne_zero]

/-- The level of the disk of initial radius `r` after the displacement `d_prop(s)`. -/
@[expose] noncomputable def bootLevel (C ε R₀ r t : ℝ) : ℝ := outgoingReach C ε R₀ t - r

/-- Section 4.4, (4.22): the disks `√(1 + |y - o|²) < r - d_prop(s)` times the torus are an
admissible family of shrinking disks on the actual chart. -/
theorem isBootDisk_chart {C ε R₀ s : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀)
    (o : ℝ × ℝ) (r : ℝ) :
    IsBootDisk bootCurve C ε (ε ^ 2 * R₀) s (bootLevel C ε R₀ r) (outgoingReachSpeed C ε)
      (fun x : BootPlane ↦ -bootRadius o x.2) (fun j x ↦ -bootRadiusDeriv o j x)
      (univ ×ˢ {y | bootRadius o y ≤ r}) := by
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) hR
  refine ⟨continuous_bootCurve, bootCurve_zero, fun t ht ↦
    (hasDerivAt_outgoingReach hε hR (ha.trans_le ht.1)).sub_const r, ?_, fun _ _ ↦ le_rfl,
    ((continuous_bootRadius o).comp continuous_snd).neg,
    fun j ↦ (continuous_bootRadiusDeriv o j).neg,
    fun j s x ↦ (hasDerivAt_bootRadius o j s x).neg, ?_, ?_⟩
  · unfold outgoingReachSpeed
    refine continuousOn_const.mul ((continuousOn_const.div
      (continuousOn_const.mul Real.continuous_sqrt.continuousOn) fun t ht ↦ ?_).add
        (continuousOn_const.div continuousOn_id fun t ht ↦ (ha.trans_le ht.1).ne'))
    exact mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (ha.trans_le ht.1)).ne'
  · refine isCompact_univ.prod (Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_bootRadius o) continuous_const) ?_)
    refine (Metric.isBounded_closedBall (x := o) (r := r)).subset fun y hy ↦ ?_
    have hsq : planarNormSq (y - o) ≤ bootRadius o y ^ 2 := by
      rw [bootRadius, Real.sq_sqrt (by unfold planarNormSq; positivity)]
      exact le_add_of_nonneg_left zero_le_one
    have hr₀ := (zero_lt_one.trans_le (one_le_bootRadius o y)).le
    have hy' : bootRadius o y ≤ r := hy
    unfold planarNormSq at hsq
    rw [Metric.mem_closedBall, dist_eq_norm, Prod.norm_def, max_le_iff]
    refine ⟨(abs_le_of_sq_le_sq ?_ hr₀).trans hy', (abs_le_of_sq_le_sq ?_ hr₀).trans hy'⟩
    · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hsq
    · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hsq
  · intro t ht x hx
    have hx' : r < bootRadius o x.2 := by
      by_contra h
      exact hx ⟨mem_univ _, not_lt.mp h⟩
    have hD := outgoingReach_nonneg hC hε hR ht.1
    unfold bootLevel
    linarith only [hx', hD]

/-- The smooth localization weight about `y_*`. -/
@[expose] noncomputable def bootWeight (o : ℝ × ℝ) (x : BootPlane) : ℝ :=
  Real.exp (-bootRadius o x.2)

/-- The coordinate derivatives of the smooth localization weight. -/
@[expose] noncomputable def bootWeightDeriv (o : ℝ × ℝ) (j : BootLetter) (x : BootPlane) : ℝ :=
  bootWeight o x * -bootRadiusDeriv o j x

/-- The smooth weight is comparable with `exp (-|y - y_*|)`. -/
theorem bootWeight_comparable (o : ℝ × ℝ) (x : BootPlane) :
    Real.exp (-1) * localDiskWeight o x.2 ≤ bootWeight o x ∧
      bootWeight o x ≤ localDiskWeight o x.2 := by
  have hq : 0 ≤ planarNormSq (x.2 - o) := by unfold planarNormSq; positivity
  unfold bootWeight localDiskWeight bootRadius
  rw [← Real.exp_add]
  constructor <;> apply Real.exp_le_exp.mpr
  · have h : √(1 + planarNormSq (x.2 - o)) ≤ 1 + √(planarNormSq (x.2 - o)) := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have h₁ := Real.sq_sqrt hq
      have h₂ := Real.sqrt_nonneg (planarNormSq (x.2 - o))
      nlinarith only [h₁, h₂]
    linarith only [h]
  · exact neg_le_neg (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))

variable {ι : Type*}

/-- The weight derivative costs at most the flux: only the slow part of the transport and the slow
part `ε ∂_ω` of `ε ∇_ω`, which has the factor `ε`, enter. -/
theorem isWeight_bootWeight {D : BootChart BootPlane BootLetter ι} {ε c a b : ℝ}
    {k : Fin 2 → Fin 2 → ℝ} {U : ℝ → Set BootPlane} (hε : 0 < ε) (hc : 2 ≤ c)
    (hT : ∀ t ∈ Ioo a b, ∀ x ∈ U t, ∀ i, |D.T t x (Sum.inr i)| ≤ c * ε)
    (hd : ∀ t ∈ Ioo a b, ∀ x ∈ U t, |D.d t x| ≤ 2) (o : ℝ × ℝ) :
    D.IsWeight bootCurve (bootLift ε k) ε c a b U (bootWeight o) (bootWeightDeriv o) := by
  have hc₀ : 0 ≤ c := (by norm_num : (0 : ℝ) ≤ 2).trans hc
  have hw : Continuous (bootWeight o) :=
    Real.continuous_exp.comp ((continuous_bootRadius o).comp continuous_snd).neg
  have hpos (x : BootPlane) : 0 ≤ bootWeight o x := (Real.exp_pos _).le
  have hderiv (i : Fin 2) (x : BootPlane) : |bootWeightDeriv o (Sum.inr i) x| ≤ bootWeight o x := by
    rw [bootWeightDeriv, abs_mul, abs_neg, abs_of_nonneg (hpos x)]
    exact mul_le_of_le_one_right (hpos x) (abs_bootRadiusDeriv_le o i x)
  have hzero (i : Fin 2) (x : BootPlane) : bootWeightDeriv o (Sum.inl i) x = 0 := by
    simp only [bootWeightDeriv, bootRadiusDeriv, neg_zero, mul_zero]
  refine ⟨hw, fun j ↦ hw.mul (continuous_bootRadiusDeriv o j).neg, hpos,
    fun j s x ↦ (hasDerivAt_bootRadius o j s x).neg.exp, ?_, ?_⟩
  · intro t ht x hx j
    rcases j with i | i
    · rw [hzero, zero_mul, abs_zero]
      exact mul_nonneg (mul_nonneg hc₀ hε.le) (hpos x)
    · rw [abs_mul, mul_comm (c * ε)]
      exact mul_le_mul (hderiv i x) (hT t ht x hx i) (abs_nonneg _) (hpos x)
  · intro t ht x hx j v
    rcases j with i | i
    · rw [hzero, zero_mul, abs_zero]
      exact mul_nonneg hc₀ (hpos x)
    · by_cases hiv : i = v
      · simp only [bootLift, hiv, ite_true]
        rw [div_mul_cancel₀ _ hε.ne', abs_mul, mul_comm c]
        exact mul_le_mul (hderiv v x) ((hd t ht x hx).trans hc) (abs_nonneg _) (hpos x)
      · simp only [bootLift, hiv, ite_false, mul_zero, abs_zero]
        exact mul_nonneg hc₀ (hpos x)

/-- The normal bound of the chart disks. The constant in the slow transport is the absolute constant
of Lemma 4.2(i), fixed before the angular construction. -/
theorem normalBound_chart {D : BootChart BootPlane BootLetter ι} {ε κ a b : ℝ}
    {k : Fin 2 → Fin 2 → ℝ} {H : ℝ → ℝ} {o : ℝ × ℝ} (hε : 0 < ε)
    (hT : ∀ t ∈ Ioo a b, ∀ x, H t < -bootRadius o x.2 → ∀ i,
      |D.T t x (Sum.inr i)| ≤ κ / 2 * ε)
    (hd : ∀ t ∈ Ioo a b, ∀ x, H t < -bootRadius o x.2 → |D.d t x| ≤ 2) :
    D.NormalBound (bootLift ε k) ε κ a b H (fun x ↦ -bootRadius o x.2)
      (fun j x ↦ -bootRadiusDeriv o j x) := by
  intro t ht x hx
  constructor
  · have hterm (i : Fin 2) : -bootRadiusDeriv o (Sum.inr i) x * D.T t x (Sum.inr i) ≤
        κ / 2 * ε := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_bootRadiusDeriv_le o i x)).trans
        (hT t ht x hx i)
    have h₀ := hterm 0
    have h₁ := hterm 1
    rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [bootRadiusDeriv, neg_zero, zero_mul, zero_add] at h₀ h₁ ⊢
    linarith only [h₀, h₁]
  · have hterm (v : Fin 2) : (∑ j, -bootRadiusDeriv o j x * (D.d t x / ε * bootLift ε k j v)) =
        -(D.d t x * bootRadiusDeriv o (Sum.inr v) x) := by
      rw [Fintype.sum_sum_type]
      have hz : (∑ i : Fin 2, -bootRadiusDeriv o (Sum.inl i) x *
          (D.d t x / ε * bootLift ε k (Sum.inl i) v)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp only [bootRadiusDeriv, neg_zero, zero_mul]
      rw [hz, zero_add, Finset.sum_eq_single v
        (fun i _ hi ↦ by simp only [bootLift, hi, ite_false, mul_zero])
        (fun h ↦ (h (Finset.mem_univ v)).elim)]
      simp only [bootLift, ite_true]
      rw [div_mul_cancel₀ _ hε.ne']
      ring
    simp only [hterm, neg_sq, mul_pow, ← Finset.mul_sum]
    have hd₂ : D.d t x ^ 2 ≤ 4 := by
      rw [← sq_abs]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hd t ht x hx) 2
      linarith only [h]
    calc
      _ ≤ D.d t x ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (sum_sq_bootRadiusDeriv_le o x) (sq_nonneg _)
      _ ≤ 4 := by linarith only [hd₂]

end NLW
