module

public import NLW.Acoustic.OuterChartBootChart

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sources of the differentiated outgoing system

Section 4.4, (4.29): on the disks the right sides are computed from the undifferentiated equations.
The terms with one spatial derivative on `d_B` have top order and are kept apart; the terms `m A_s`
and `Y_l` belong to the left side. All others are collected here.
-/

public section

namespace NLW

open Set Multiset
open scoped Topology

/-- Derivatives other than none and one spatial letter. -/
@[expose] def IsChartRest (a : Multiset ChartMixed) : Prop :=
  ¬a = 0 ∧ ¬ChartJet.IsSpatialLetter a

instance instDecidableRestOuterChartBootSource : DecidablePred IsChartRest :=
  fun a ↦ inferInstanceAs (Decidable (¬a = 0 ∧ ¬ChartJet.IsSpatialLetter a))

/-- Derivatives other than none and one `ε² ∂ₛ`. -/
@[expose] def IsChartTimeRest (a : Multiset ChartMixed) : Prop := ¬a = 0 ∧ ¬a = {none}

instance instDecidableTimeRestOuterChartBootSource : DecidablePred IsChartTimeRest :=
  fun a ↦ inferInstanceAs (Decidable (¬a = 0 ∧ ¬a = {none}))

namespace ChartJet

variable (u v : ChartJet) (s : Multiset ChartMixed) (t : ℝ) (x : BootPlane)

theorem mul_eq_rest : mul u v s t x = u 0 t x * v s t x + (part IsSpatialLetter u v s t x +
    part IsChartRest u v s t x) := by
  rw [mul_eq_part_add (fun a ↦ a = 0), part_zero,
    part_split (P := fun a ↦ ¬a = 0) (Q := IsSpatialLetter)]
  congr 2
  refine congrFun (congrFun (congrFun (part_congr (fun a ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩) u v) s) t) x
  rintro rfl
  exact absurd h.1 (by simp)

theorem mul_eq_timeRest : mul u v s t x = u 0 t x * v s t x + (part (fun a ↦ a = {none}) u v s t x +
    part IsChartTimeRest u v s t x) := by
  rw [mul_eq_part_add (fun a ↦ a = 0), part_zero,
    part_split (P := fun a ↦ ¬a = 0) (Q := fun a ↦ a = {none})]
  congr 2
  refine congrFun (congrFun (congrFun (part_congr (fun a ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩) u v) s) t) x
  rintro rfl
  exact absurd h (by simp)

theorem mul_eq_nonzero : mul u v s t x = u 0 t x * v s t x +
    part (fun a ↦ ¬a = 0) u v s t x := by
  rw [mul_eq_part_add (fun a ↦ a = 0), part_zero]

end ChartJet

namespace ChartSystem

variable (S : ChartSystem) (ε : ℝ) (η : BootLetter → Fin 2 → ℝ)

/-- The source `F_{ml}` of (4.29) without the terms of top order. -/
@[expose] noncomputable def velocityRest (s : Multiset ChartMixed) (t : ℝ) (x : BootPlane) : ℝ :=
  ε ^ 2 * S.f s t x +
    (-(ε ^ 2)⁻¹ * ChartJet.part IsChartTimeRest (S.A ε) (S.w.shift none) s t x +
    ((-1) * ChartJet.mul S.g (ChartJet.mul S.q S.w) s t x +
    ((-1) * ChartJet.part (fun a ↦ ¬a = 0) S.c S.w s t x +
    ((∑ j, (-1) * ChartJet.part IsChartRest (S.T₁ j) (S.w.shift (some j)) s t x) +
      ∑ j, ∑ v, -(η j v / 2) *
        ChartJet.part IsChartRest S.d ((S.p v).shift (some j)) s t x))))

/-- The terms of the first equation with one spatial derivative on `d_B`. -/
@[expose] noncomputable def velocityCross (s : Multiset ChartMixed) (t : ℝ) (x : BootPlane) : ℝ :=
  ∑ j, ∑ v, -(η j v / 2) *
    ChartJet.part ChartJet.IsSpatialLetter S.d ((S.p v).shift (some j)) s t x

/-- The source `H_{ml}` of (4.29) without the terms of top order. -/
@[expose] noncomputable def gradientRest (v : Fin 2) (s : Multiset ChartMixed) (t : ℝ)
    (x : BootPlane) : ℝ :=
  ∑ j, -(η j v / 2) * ChartJet.part IsChartRest S.d S.w (some j ::ₘ s) t x

/-- The terms of the second equation with one spatial derivative on `d_B`. -/
@[expose] noncomputable def gradientCross (v : Fin 2) (s : Multiset ChartMixed) (t : ℝ)
    (x : BootPlane) : ℝ :=
  ∑ j, -(η j v / 2) * ChartJet.part ChartJet.IsSpatialLetter S.d S.w (some j ::ₘ s) t x

variable {S ε η} {c a b : ℝ} {K m l : ℕ} {H : ℝ → ℝ} {height : BootPlane → ℝ}

private theorem sum_spatial_transport (m : ℕ) (I : Fin l → BootLetter) (t : ℝ) (x : BootPlane) :
    ∑ j, ChartJet.part ChartJet.IsSpatialLetter (S.T₁ j) (S.w.shift (some j))
        (chartWord m (chartIndex I)) t x =
      ∑ J, chartSlope (fun i j ↦ S.T₁ j {some i} t x) I J *
        S.w (chartWord m (chartIndex J)) t x := by
  rw [sum_chartSlope_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ChartJet.part_spatial]
  conv_lhs => unfold chartIndex
  rw [Multiset.map_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply, ChartJet.shift]
  rw [chartIndex_update, ← cons_some_chartWord]
  rfl

private theorem radial_reaction (ε : ℝ) (m : ℕ) (σ : Multiset BootLetter) (t : ℝ)
    (x : BootPlane) : (ε ^ 2)⁻¹ * ChartJet.part (fun a ↦ a = {none}) (S.A ε) (S.w.shift none)
        (chartWord m σ) t x =
      m * ((ε ^ 2)⁻¹ * S.A ε {none} t x) * S.w (chartWord m σ) t x := by
  rw [ChartJet.part_none]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel, ChartJet.shift, cons_none_chartWord]
    ring

/-- The right side of the first equation of (4.29) on the disks. -/
theorem IsSystem.velocity_source
    (hS : S.IsSystem ε c a b (K + 1) η fun t ↦ {x | H t < height x}) (hε : ε ≠ 0)
    (hH : ContinuousOn H (Icc a b)) (hh : Continuous height) (hml : m + l ≤ K)
    (I : Fin l → BootLetter) {t : ℝ} (ht : t ∈ Ioo a b) {x : BootPlane} (hx : H t < height x) :
    (S.chart ε η m l).F t x I = S.velocityRest ε η (chartWord m (chartIndex I)) t x +
      S.velocityCross η (chartWord m (chartIndex I)) t x := by
  set s := chartWord m (chartIndex I) with hs
  have h := hS.velocity_word hε hH hh (s := s) (by rw [hs, card_word]; exact hml) ht hx
  have hR : ∑ J, (S.c 0 t x * bootUnit I J + chartSlope (fun i j ↦ S.T₁ j {some i} t x) I J) *
      S.w (chartWord m (chartIndex J)) t x = S.c 0 t x * S.w s t x +
        ∑ j, ChartJet.part ChartJet.IsSpatialLetter (S.T₁ j) (S.w.shift (some j)) s t x := by
    rw [hs, sum_spatial_transport]
    simp only [add_mul, Finset.sum_add_distrib, bootUnit, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hA := radial_reaction (S := S) ε m (chartIndex I) t x
  rw [← hs] at hA
  have hP : (1 + ε * S.d 0 t x) / (2 * ε) * (∑ j, ∑ v, η j v * S.p v (some j ::ₘ s) t x) =
      (∑ j, ∑ v, η j v / (2 * ε) * (S.p v (some j ::ₘ s) t x +
        ε * ChartJet.mul S.d ((S.p v).shift (some j)) s t x)) +
      ((∑ j, ∑ v, -(η j v / 2) *
        ChartJet.part ChartJet.IsSpatialLetter S.d ((S.p v).shift (some j)) s t x) +
      ∑ j, ∑ v, -(η j v / 2) *
        ChartJet.part IsChartRest S.d ((S.p v).shift (some j)) s t x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [ChartJet.mul_eq_rest S.d]
    simp only [ChartJet.shift]
    field_simp
    ring
  have hT : ∑ j, (S.T₀ j / ε + S.T₁ j 0 t x) * S.w (some j ::ₘ s) t x =
      (∑ j, (S.T₀ j / ε * S.w (some j ::ₘ s) t x +
        ChartJet.mul (S.T₁ j) (S.w.shift (some j)) s t x)) +
      ((∑ j, (-1) * ChartJet.part IsChartRest (S.T₁ j) (S.w.shift (some j)) s t x) -
        ∑ j, ChartJet.part ChartJet.IsSpatialLetter (S.T₁ j) (S.w.shift (some j)) s t x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ChartJet.mul_eq_rest (S.T₁ j)]
    simp only [ChartJet.shift]
    ring
  rw [ChartJet.mul_eq_timeRest (S.A ε), ChartJet.mul_eq_nonzero S.c] at h
  change S.A ε 0 t x * ((ε ^ 2)⁻¹ * S.w (none ::ₘ s) t x) +
    (∑ j, (S.T₀ j / ε + S.T₁ j 0 t x) * S.w (some j ::ₘ s) t x) +
    (1 + ε * S.d 0 t x) / (2 * ε) * (∑ j, ∑ v, η j v * S.p v (some j ::ₘ s) t x) +
    (m * ((ε ^ 2)⁻¹ * S.A ε {none} t x) * S.w s t x +
      ∑ J, (S.c 0 t x * bootUnit I J + chartSlope (fun i j ↦ S.T₁ j {some i} t x) I J) *
        S.w (chartWord m (chartIndex J)) t x) = _
  rw [hR, hT, hP, ← hA]
  unfold velocityRest velocityCross
  have e : S.w.shift none s t x = S.w (none ::ₘ s) t x := rfl
  rw [e] at h
  linear_combination h

/-- The right side of the second equation of (4.29) on the disks. -/
theorem IsSystem.gradient_source
    (hS : S.IsSystem ε c a b (K + 1) η fun t ↦ {x | H t < height x}) (hε : ε ≠ 0)
    (hH : ContinuousOn H (Icc a b)) (hh : Continuous height) (hml : m + l ≤ K)
    (I : Fin l → BootLetter) (v : Fin 2) {t : ℝ} (ht : t ∈ Ioo a b) {x : BootPlane}
    (hx : H t < height x) :
    (S.chart ε η m l).H t x v I = S.gradientRest η v (chartWord m (chartIndex I)) t x +
      S.gradientCross η v (chartWord m (chartIndex I)) t x := by
  set s := chartWord m (chartIndex I) with hs
  have h := hS.gradient_word hε hH hh (s := s) (by rw [hs, card_word]; exact hml) ht hx v
  have hP : (1 + ε * S.d 0 t x) / (2 * ε) * (∑ j, η j v * S.w (some j ::ₘ s) t x) =
      (∑ j, η j v / (2 * ε) * (S.w (some j ::ₘ s) t x +
        ε * ChartJet.mul S.d S.w (some j ::ₘ s) t x)) +
      ((∑ j, -(η j v / 2) * ChartJet.part IsChartRest S.d S.w (some j ::ₘ s) t x) +
        ∑ j, -(η j v / 2) *
          ChartJet.part ChartJet.IsSpatialLetter S.d S.w (some j ::ₘ s) t x) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ChartJet.mul_eq_rest S.d]
    field_simp
    ring
  change (ε ^ 2)⁻¹ * S.p v (none ::ₘ s) t x + (1 + ε * S.d 0 t x) / (2 * ε) *
    (∑ j, η j v * S.w (some j ::ₘ s) t x) = _
  rw [hP]
  unfold gradientRest gradientCross
  linear_combination h

end ChartSystem

end NLW
