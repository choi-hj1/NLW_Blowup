module

public import NLW.Acoustic.OuterChartDataSlope
public import NLW.Angular.OutgoingPrimitive

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficients of the outgoing waves as smooth functions of the radius

Section 4.1, (4.5): for `n > 0` and `K ≥ 0`, the root, the damping, the angular displacement and the
spatial translation of one outgoing wave are smooth on the open branch where the discriminant is
positive. They do not involve the envelope.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

/-- A smooth map of the line into an open interval which is the identity on a
smaller closed interval. -/
theorem exists_outerChartClamp {a a' b' b : ℝ} (h₁ : a < a') (h₂ : a' ≤ b') (h₃ : b' < b) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ s ∈ Icc a' b', σ s = s) ∧ ∀ s, σ s ∈ Ioo a b := by
  let χ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((s - a) / (a' - a)) *
    Real.smoothTransition ((b - s) / (b - b'))
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have h₀ (s : ℝ) : 0 ≤ χ s :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have h1 (s : ℝ) : χ s ≤ 1 :=
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
  refine ⟨fun s ↦ χ s * s + (1 - χ s) * a', ?_, fun s hs ↦ ?_, fun s ↦ ?_⟩
  · exact (hχ.mul contDiff_id).add ((contDiff_const.sub hχ).mul contDiff_const)
  · have e : χ s = 1 := by
      have e₁ : Real.smoothTransition ((s - a) / (a' - a)) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h₁)).mpr
          (sub_le_sub_right hs.1 a))
      have e₂ : Real.smoothTransition ((b - s) / (b - b')) = 1 :=
        Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr h₃)).mpr
          (sub_le_sub_left hs.2 b))
      change _ * _ = _
      rw [e₁, e₂, one_mul]
    change χ s * s + (1 - χ s) * a' = s
    rw [e]
    ring
  · have ha' : a' ∈ Ioo a b := ⟨h₁, h₂.trans_lt h₃⟩
    by_cases hs : s ∈ Ioo a b
    · exact (convex_Ioo a b) hs ha' (h₀ s) (sub_nonneg.mpr (h1 s)) (by ring)
    · have e : χ s = 0 := by
        rcases not_and_or.mp hs with h | h
        · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp h))
              (sub_pos.mpr h₁).le)) _
        · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (not_lt.mp h))
              (sub_pos.mpr h₃).le))
      change χ s * s + (1 - χ s) * a' ∈ Ioo a b
      rw [e]
      simpa using ha'

/-- An integral from a fixed point is smooth on an open interval on which the
integrand is smooth. -/
theorem outerChart_contDiffOn_integral {U : Set ℝ} (hU : IsOpen U) (hc : U.OrdConnected) {a : ℝ}
    (ha : a ∈ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (fun u ↦ ∫ t in a..u, f t) U := by
  have hd (u : ℝ) (hu : u ∈ U) : HasDerivAt (fun u ↦ ∫ t in a..u, f t) (f u) u := by
    refine intervalIntegral.integral_hasDerivAt_right
      ((hf.continuousOn.mono (hc.uIcc_subset ha hu)).intervalIntegrable)
      (hf.continuousOn.stronglyMeasurableAtFilter hU u hu)
      ((hf.continuousOn u hu).continuousAt (hU.mem_nhds hu))
  refine (contDiffOn_infty_iff_deriv_of_isOpen hU).mpr
    ⟨fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt, ?_⟩
  exact hf.congr fun u hu ↦ (hd u hu).deriv

variable {n K : ℝ} {k : ℝ × ℝ}

/-- The open interval of radii on which the outgoing root is smooth. -/
@[expose] def outerChartBranch (n K : ℝ) : Set ℝ := {t | 0 < outgoingDiscriminant n K t}

theorem isOpen_outerChartBranch (n K : ℝ) : IsOpen (outerChartBranch n K) := by
  refine isOpen_lt continuous_const ?_
  unfold outgoingDiscriminant
  fun_prop

theorem mem_outerChartBranch (hK : 0 ≤ K) {t : ℝ} (ht : t ≤ 1) : t ∈ outerChartBranch n K :=
  zero_lt_one.trans_le (one_le_outgoing_discriminant hK ht)

theorem ordConnected_outerChartBranch (hK : 0 ≤ K) : (outerChartBranch n K).OrdConnected := by
  refine ⟨fun x _ y hy z hz ↦ ?_⟩
  change 0 < outgoingDiscriminant n K z
  have h : outgoingDiscriminant n K y ≤ outgoingDiscriminant n K z := by
    unfold outgoingDiscriminant
    refine sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hz.2 1) hK) (sq_nonneg n)) 1
  exact lt_of_lt_of_le hy h

private theorem root_branch (hn : 0 < n) : ContDiffOn ℝ ∞ (outgoingRoot n K) (outerChartBranch n K) :=
  fun _ ht ↦ (contDiffAt_outgoing_root hn.ne' ht).contDiffWithinAt

/-- The root is smooth on the branch. -/
theorem contDiffOn_outerChartRoot (hn : 0 < n) :
    ContDiffOn ℝ ∞ (outgoingRoot n K) (outerChartBranch n K) := root_branch hn

private theorem gap_ne_zero (hn : 0 < n) {t : ℝ} (ht : t ∈ outerChartBranch n K) :
    outgoingGap n K t ≠ 0 := by
  have hD : 0 < outgoingDiscriminant n K t := ht
  rw [outgoingGap, outgoing_root_gap hn.ne' hD.le]
  exact mul_ne_zero hn.ne' (Real.sqrt_pos.mpr hD).ne'

private theorem gap_branch (hn : 0 < n) : ContDiffOn ℝ ∞ (outgoingGap n K) (outerChartBranch n K) :=
  contDiffOn_const.sub ((contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)).mul
    (root_branch hn))

private theorem linear_branch (hn : 0 < n) :
    ContDiffOn ℝ ∞ (outgoingIncidentLinear n K) (outerChartBranch n K) :=
  ((contDiffOn_const.sub ((contDiffOn_id.sub contDiffOn_const).mul (root_branch hn))).mul
    (root_branch hn)).div ((gap_branch hn).pow 2) fun _ ht ↦ pow_ne_zero 2 (gap_ne_zero hn ht)

private theorem nonlinear_branch (hn : 0 < n) :
    ContDiffOn ℝ ∞ (outgoingIncidentNonlinear n K) (outerChartBranch n K) :=
  ((root_branch hn).pow 2).div (gap_branch hn) fun _ ht ↦ gap_ne_zero hn ht

/-- The accumulated phase of the root is smooth on the branch. -/
theorem contDiffOn_outerChartPhase (hn : 0 < n) (hK : 0 ≤ K) :
    ContDiffOn ℝ ∞ (fun u ↦ ∫ t in (1 : ℝ)..u, outgoingRoot n K t) (outerChartBranch n K) :=
  outerChart_contDiffOn_integral (isOpen_outerChartBranch n K) (ordConnected_outerChartBranch hK)
    (mem_outerChartBranch hK le_rfl) (root_branch hn)

/-- The damping factor is smooth on the branch. -/
theorem contDiffOn_outerChartDamping (hn : 0 < n) (hK : 0 ≤ K) :
    ContDiffOn ℝ ∞ (outgoingDamping (outgoingIncidentLinear n K)) (outerChartBranch n K) :=
  (outerChart_contDiffOn_integral (isOpen_outerChartBranch n K) (ordConnected_outerChartBranch hK)
    (mem_outerChartBranch hK le_rfl) (linear_branch hn)).exp

/-- The angular displacement per unit amplitude is smooth on the branch. -/
theorem contDiffOn_outerChartDisplacement (hn : 0 < n) (hK : 0 ≤ K) :
    ContDiffOn ℝ ∞ (outgoingDisplacement (outgoingIncidentLinear n K)
      (outgoingIncidentNonlinear n K)) (outerChartBranch n K) :=
  outerChart_contDiffOn_integral (isOpen_outerChartBranch n K) (ordConnected_outerChartBranch hK)
    (mem_outerChartBranch hK le_rfl) ((nonlinear_branch hn).mul (contDiffOn_outerChartDamping hn hK))

/-- The spatial translation is smooth on the branch. -/
theorem contDiffOn_outerChartTranslation (hn : 0 < n) :
    ContDiffOn ℝ ∞ (outgoingTranslation (outgoingIncidentVelocity n k))
      (outerChartBranch n (planarNormSq k)) := by
  have hK : 0 ≤ planarNormSq k := by unfold planarNormSq; positivity
  have h := outerChart_contDiffOn_integral (isOpen_outerChartBranch n _) (ordConnected_outerChartBranch hK)
    (mem_outerChartBranch hK le_rfl) (f := fun t ↦ 1 / (2 * outgoingGap n (planarNormSq k) t))
    (contDiffOn_const.div (contDiffOn_const.mul (gap_branch hn)) fun _ ht ↦
      mul_ne_zero two_ne_zero (gap_ne_zero hn ht))
  refine (h.smul (contDiffOn_const (c := k))).congr fun u _ ↦ ?_
  exact intervalIntegral.integral_smul_const _ _

end NLW
