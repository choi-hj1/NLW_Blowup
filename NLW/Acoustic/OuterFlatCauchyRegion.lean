module

public import NLW.Acoustic.OuterFlatCauchyStep

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The profile bounds slightly beyond the final time

Lemma B.4(iii), shrinking domains: the bounds of the outgoing profiles on the disks up to `s = 3 /
2` persist, with slightly larger constants, up to a later time which may depend on all parameters.
This gives room beyond `s = 3 / 2` for the continuation of the solution.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {O : OuterProfile} {F : OuterFrame} {ε κ C R₀ r : ℝ} {o : ℝ × ℝ}

/-- A point with the same slow variables, the same values of all periodic
functions, and angles in a fixed compact set. -/
private theorem exists_angle_rep (Y : InwardTraceParameters) : ∃ Y' : InwardTraceParameters,
    Y'.1 = Y.1 ∧ Y'.2 ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi) ∧
      ∀ f : OuterChartPoint → ℝ, OuterChartPeriodic f → ∀ t, f (t, Y) = f (t, Y') := by
  refine ⟨outerChartSection (outerChartCover Y), rfl, ?_, fun f hf t ↦
    (outerChartField_cover hf t Y).symm⟩
  have h (a : UnitAddCircle) :
      2 * Real.pi * (AddCircle.equivIco 1 0 a : ℝ) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
    obtain ⟨h₁, h₂⟩ := (AddCircle.equivIco 1 0 a).2
    exact ⟨mul_nonneg Real.two_pi_pos.le h₁, mul_le_of_le_one_right Real.two_pi_pos.le
      (h₂.le.trans_eq (zero_add 1))⟩
  exact ⟨h _, h _⟩

/-- A bound at the time `3 / 2` persists for a short time with a small loss. -/
private theorem exists_late_bound (hC : 0 ≤ C) (hε : 0 < ε) (hR : 0 < R₀)
    (hs : ε ^ 2 * R₀ ≤ 3 / 2) {f : OuterChartPoint → ℝ} (hf : Continuous f)
    (hp : OuterChartPeriodic f) {b ν : ℝ} (hν : 0 < ν)
    (h : ∀ Y : InwardTraceParameters, Y.1 ∈ slowDisk C ε R₀ r o (3 / 2) → f (3 / 2, Y) ≤ b) :
    ∃ e, 3 / 2 < e ∧ ∀ e' ≤ e, ∀ t ∈ Icc (3 / 2) e', ∀ Y : InwardTraceParameters,
      Y.1 ∈ slowDisk C ε R₀ r o t → f (t, Y) ≤ b + ν := by
  have hcomp : IsCompact (Icc (1 : ℝ) 2 ×ˢ (Metric.closedBall o (|r| + 1) ×ˢ
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)))) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc))
  obtain ⟨μ, hμ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous hf.continuousOn) ν hν
  refine ⟨3 / 2 + min (μ / 2) (1 / 2), lt_add_of_pos_right _ (by positivity), ?_⟩
  intro e' he' t ht Y hY
  obtain ⟨Y', h₁, h₂, h₃⟩ := exists_angle_rep Y
  rw [h₃ f hp]
  have ht₁ : t - 3 / 2 ≤ min (μ / 2) (1 / 2) := by linarith only [ht.2, he']
  have hY₀ : Y.1 ∈ slowDisk C ε R₀ r o (3 / 2) :=
    slowDisk_antitone hC hε hR le_rfl hs ht.1 hY
  have hball : Y'.1 ∈ Metric.closedBall o (|r| + 1) := by
    rw [h₁, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    obtain ⟨k₁, k₂⟩ := abs_sub_le_bootRadius o Y.1
    have k₃ : bootRadius o Y.1 < r - outgoingReach C ε R₀ (3 / 2) := hY₀
    have k₄ : 0 ≤ outgoingReach C ε R₀ (3 / 2) := by
      have := outgoingReach_mono (C := C) hC hε hR le_rfl hs
      rwa [outgoingReach_initial] at this
    have k₅ := le_abs_self r
    exact max_le (by linarith only [k₁, k₃, k₄, k₅]) (by linarith only [k₂, k₃, k₄, k₅])
  have m₁ : ((t, Y') : OuterChartPoint) ∈ Icc (1 : ℝ) 2 ×ˢ (Metric.closedBall o (|r| + 1) ×ˢ
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) := by
    refine ⟨⟨by linarith only [ht.1], ?_⟩, hball, h₂⟩
    have := ht₁.trans (min_le_right _ _)
    linarith only [this]
  have m₂ : ((3 / 2, Y') : OuterChartPoint) ∈ Icc (1 : ℝ) 2 ×ˢ (Metric.closedBall o (|r| + 1) ×ˢ
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi))) :=
    ⟨⟨by norm_num, by norm_num⟩, hball, h₂⟩
  have hd : dist ((t, Y') : OuterChartPoint) (3 / 2, Y') < μ := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have := ht₁.trans (min_le_left _ _)
    linarith only [this, hμ]
  have h₄ := hu _ m₁ _ m₂ hd
  rw [Real.dist_eq] at h₄
  have h₅ := h Y' (by rw [h₁]; exact hY₀)
  linarith only [(abs_lt.mp h₄).2, h₅]

/-- Appendix B.2: the bounds for the flux condition from the bounds of the profiles on the disks up
to `s = 3 / 2`. -/
theorem exists_chartRegion (hO : O.Smooth) (hp : O.Periodic) (hC : 0 < C) (hε : 0 < ε) (hR : 0 < R₀)
    (hs : ε ^ 2 * R₀ ≤ 3 / 2) (hU : ∀ z, O.speed F ε z ≠ 0)
    (h : ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2), ∀ x ∈ bootSlabDisk C ε R₀ r o t,
      3 / 4 ≤ O.speed F ε (t, outerChartSection x) ∧ |O.d ε (t, outerChartSection x)| ≤ 2 ∧
        ∀ i, |outerCoeff F.D (Sum.inr i) / ε +
          O.T₁ F ε (Sum.inr i) (t, outerChartSection x)| ≤ κ / 2 * ε) :
    ∃ e, 3 / 2 < e ∧ IsChartRegion O F ε κ C R₀ r e o := by
  -- The bounds at all real angles.
  have hall (t : ℝ) (ht : t ∈ Icc (ε ^ 2 * R₀) (3 / 2)) (Y : InwardTraceParameters)
      (hY : Y.1 ∈ slowDisk C ε R₀ r o t) : 3 / 4 ≤ O.speed F ε (t, Y) ∧ |O.d ε (t, Y)| ≤ 2 ∧
        ∀ i, |outerCoeff F.D (Sum.inr i) / ε + O.T₁ F ε (Sum.inr i) (t, Y)| ≤ κ / 2 * ε := by
    have h₁ := h t ht _ (cover_mem_slab hY)
    have e₁ : O.speed F ε (t, outerChartSection (outerChartCover Y)) = O.speed F ε (t, Y) :=
      outerChartField_cover hp.speed t Y
    have e₂ : O.d ε (t, outerChartSection (outerChartCover Y)) = O.d ε (t, Y) :=
      outerChartField_cover hp.d t Y
    have e₃ (i : Fin 2) : O.T₁ F ε (Sum.inr i) (t, outerChartSection (outerChartCover Y)) =
        O.T₁ F ε (Sum.inr i) (t, Y) := outerChartField_cover (hp.T₁ _) t Y
    rw [e₁, e₂] at h₁
    simp only [e₃] at h₁
    exact h₁
  have hsys := hO.system (F := F) (ε := ε) (w := fun _ ↦ 0) (p := fun _ _ ↦ 0) hU contDiff_const
    (fun _ ↦ contDiff_const) fun z ↦ by simpa using hU z
  have hend : (3 / 2 : ℝ) ∈ Icc (ε ^ 2 * R₀) (3 / 2) := ⟨hs, le_rfl⟩
  obtain ⟨e₁, he₁, b₁⟩ := exists_late_bound (r := r) (o := o) (f := fun z ↦ -O.speed F ε z)
    (b := -(3 / 4)) (ν := 1 / 12) hC.le hε hR hs hO.speed.continuous.neg
    ((hp.speed (F := F) (ε := ε)).map₂ (outerChartPeriodic_const (0 : ℝ)) fun a _ ↦ -a)
    (by norm_num) fun Y hY ↦ neg_le_neg (hall _ hend Y hY).1
  obtain ⟨e₂, he₂, b₂⟩ := exists_late_bound (r := r) (o := o) (f := fun z ↦ |O.d ε z|)
    (b := 2) (ν := 1 / 10) hC.le hε hR hs hO.d.continuous.abs
    ((hp.d (ε := ε)).map₂ (outerChartPeriodic_const (0 : ℝ)) fun a _ ↦ |a|)
    (by norm_num) fun Y hY ↦ (hall _ hend Y hY).2.1
  have hslow (i : Fin 2) := exists_late_bound (r := r) (o := o)
    (f := fun z ↦ |outerCoeff F.D (Sum.inr i) / ε + O.T₁ F ε (Sum.inr i) z|)
    (b := κ / 2 * ε) (ν := C / 200 * ε) hC.le hε hR hs
    (continuous_const.add (hsys.T₁ (Sum.inr i)).continuous).abs
    ((hp.T₁ (F := F) (ε := ε) (Sum.inr i)).map₂ (outerChartPeriodic_const (0 : ℝ))
      fun a _ ↦ |outerCoeff F.D (Sum.inr i) / ε + a|)
    (by positivity) fun Y hY ↦ (hall _ hend Y hY).2.2 i
  obtain ⟨e₃, he₃, b₃⟩ := hslow 0
  obtain ⟨e₄, he₄, b₄⟩ := hslow 1
  have m₁ : min (min e₁ e₂) (min e₃ e₄) ≤ e₁ := (min_le_left _ _).trans (min_le_left _ _)
  have m₂ : min (min e₁ e₂) (min e₃ e₄) ≤ e₂ := (min_le_left _ _).trans (min_le_right _ _)
  have m₃ : min (min e₁ e₂) (min e₃ e₄) ≤ e₃ := (min_le_right _ _).trans (min_le_left _ _)
  have m₄ : min (min e₁ e₂) (min e₃ e₄) ≤ e₄ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min (min e₁ e₂) (min e₃ e₄), lt_min (lt_min he₁ he₂) (lt_min he₃ he₄), ?_, ?_, ?_⟩
  · intro t ht Y hY
    rcases le_total t (3 / 2) with h₁ | h₁
    · exact (by norm_num : (2 : ℝ) / 3 ≤ 3 / 4).trans (hall t ⟨ht.1, h₁⟩ Y hY).1
    · have := b₁ _ m₁ t ⟨h₁, ht.2⟩ Y hY
      linarith only [this]
  · intro t ht Y hY
    rcases le_total t (3 / 2) with h₁ | h₁
    · exact (hall t ⟨ht.1, h₁⟩ Y hY).2.1.trans (by norm_num)
    · have := b₂ _ m₂ t ⟨h₁, ht.2⟩ Y hY
      linarith only [this]
  · intro t ht Y hY i
    have hpos : 0 ≤ C / 200 * ε := by positivity
    rcases le_total t (3 / 2) with h₁ | h₁
    · have := (hall t ⟨ht.1, h₁⟩ Y hY).2.2 i
      linarith only [this, hpos]
    · have h₂ : |outerCoeff F.D (Sum.inr i) / ε + O.T₁ F ε (Sum.inr i) (t, Y)| ≤
          κ / 2 * ε + C / 200 * ε := by
        match i with
        | 0 => exact b₃ _ m₃ t ⟨h₁, ht.2⟩ Y hY
        | 1 => exact b₄ _ m₄ t ⟨h₁, ht.2⟩ Y hY
      linarith only [h₂]

end NLW
