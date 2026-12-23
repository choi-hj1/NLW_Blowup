module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Backward bounds for scalar energies

An integrating factor applied to the squared energy allows square-root
regularization even when the energy vanishes. A source supported below a
finite terminal time gives the same bound as a half-line integral.
-/

public section

open MeasureTheory Set

namespace NLW

variable {E g D : ℝ → ℝ} {a t T C : ℝ}

/-- Backward Gronwall with a terminal trace, using a lower bound on the derivative
of the squared energy on the interior and an interval-integrable source. -/
theorem backward_energy_gronwall_of_sq_deriv_lower_bound
    (ht : t ∈ Icc a T) (hE : ContinuousOn E (Icc a T))
    (hE₀ : ∀ s ∈ Icc a T, 0 ≤ E s) (hg₀ : ∀ s ∈ Ioo a T, 0 ≤ g s)
    (hg : IntervalIntegrable g volume a T)
    (hD : ∀ s ∈ Ioo a T, HasDerivAt (fun r ↦ E r ^ 2) (D s) s)
    (hbound : ∀ s ∈ Ioo a T, -(2 * E s * (C * E s + g s)) ≤ D s) :
    E t ≤ Real.exp (C * (T - t)) * E T +
      ∫ s in t..T, Real.exp (C * (s - t)) * g s := by
  let w (s : ℝ) := Real.exp (C * (s - t))
  have hw : Continuous w := Real.continuous_exp.comp (continuous_const.mul
    (continuous_id.sub continuous_const))
  have hw₀ (s : ℝ) : 0 < w s := Real.exp_pos _
  have hwD (s : ℝ) : HasDerivAt w (C * w s) s := by
    simpa only [w, id_eq, one_mul, mul_one, sub_zero, mul_comm] using
      (((hasDerivAt_id s).sub_const t).const_mul C).exp
  have hsub : Icc t T ⊆ Icc a T := Icc_subset_Icc ht.1 le_rfl
  have hgi : IntegrableOn (fun s ↦ w s * g s) (Icc t T) := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mp
    exact (hg.mono_set (uIcc_subset_uIcc ((uIcc_of_le (ht.1.trans ht.2)).symm ▸ ht)
      right_mem_uIcc)).continuousOn_mul hw.continuousOn
  apply le_of_forall_pos_le_add
  intro ε hε
  let Q (s : ℝ) := w s ^ 2 * E s ^ 2 + ε ^ 2
  let Q' (s : ℝ) := w s ^ 2 * (2 * C * E s ^ 2 + D s)
  have hQpos (s : ℝ) : 0 < Q s := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_pos hε)
  have hQ : ContinuousOn Q (Icc t T) :=
    ((hw.continuousOn.pow 2).mul ((hE.mono hsub).pow 2)).add continuousOn_const
  have hU (s : ℝ) : w s * E s ≤ Real.sqrt (Q s) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact le_add_of_nonneg_right (sq_nonneg ε)
  have hQD (s : ℝ) (hs : s ∈ Ioo t T) : HasDerivAt Q (Q' s) s := by
    have hs' : s ∈ Ioo a T := ⟨ht.1.trans_lt hs.1, hs.2⟩
    convert (((hwD s).pow 2).mul (hD s hs')).add_const (ε ^ 2) using 1
    dsimp [Q']
    ring
  have hlower (s : ℝ) (hs : s ∈ Ioo t T) :
      -(w s * g s) ≤ Q' s / (2 * Real.sqrt (Q s)) := by
    have hs' : s ∈ Ioo a T := ⟨ht.1.trans_lt hs.1, hs.2⟩
    have hden : 0 < 2 * Real.sqrt (Q s) :=
      mul_pos two_pos (Real.sqrt_pos.2 (hQpos s))
    apply (le_div_iff₀ hden).2
    calc
      -(w s * g s) * (2 * Real.sqrt (Q s)) ≤ -(w s * g s) * (2 * (w s * E s)) :=
        mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (hU s)
          two_pos.le) (neg_nonpos.mpr (mul_nonneg (hw₀ s).le (hg₀ s hs')))
      _ = w s ^ 2 * (2 * C * E s ^ 2 + -(2 * E s * (C * E s + g s))) := by ring
      _ ≤ Q' s := mul_le_mul_of_nonneg_left (add_le_add_right (hbound s hs') _)
        (sq_nonneg _)
  have hstep := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := fun s ↦ -Real.sqrt (Q s)) (g' := fun s ↦ -(Q' s / (2 * Real.sqrt (Q s))))
    ht.2 (Real.continuous_sqrt.comp_continuousOn hQ).neg
    (fun s hs ↦ ((hQD s hs).sqrt (hQpos s).ne').neg.hasDerivWithinAt)
    hgi (fun s hs ↦ neg_le.mp (hlower s hs))
  have hstart : E t ≤ Real.sqrt (Q t) := by
    simpa only [w, sub_self, mul_zero, Real.exp_zero, one_mul] using
      hU t
  have hend : Real.sqrt (Q T) ≤ w T * E T + ε := by
    have hnonneg := mul_nonneg (hw₀ T).le (hE₀ T (right_mem_Icc.mpr (ht.1.trans ht.2)))
    apply (Real.sqrt_le_left (add_nonneg hnonneg hε.le)).2
    have hcross := mul_nonneg hnonneg hε.le
    dsimp [Q]
    nlinarith only [hcross]
  change E t ≤ w T * E T + (∫ s in t..T, w s * g s) + ε
  linarith only [hstart, hend, hstep]

/-- A nonnegative energy with zero terminal value satisfies the backward
exponential integral bound even if it vanishes inside the interval. -/
theorem backward_energy_gronwall
    (ht : t ∈ Icc a T) (hE : ContinuousOn E (Icc a T))
    (hE₀ : ∀ s ∈ Icc a T, 0 ≤ E s) (hg₀ : ∀ s ∈ Ioo a T, 0 ≤ g s)
    (hg : IntervalIntegrable g volume a T) (hT : E T = 0)
    (hD : ∀ s ∈ Ioo a T, HasDerivAt (fun r ↦ E r ^ 2) (D s) s)
    (hbound : ∀ s ∈ Ioo a T, |D s| ≤ 2 * E s * (C * E s + g s)) :
    E t ≤ ∫ s in t..T, Real.exp (C * (s - t)) * g s := by
  have h := backward_energy_gronwall_of_sq_deriv_lower_bound ht hE hE₀ hg₀ hg hD
    (fun s hs ↦ (abs_le.mp (hbound s hs)).1)
  simpa only [hT, mul_zero, zero_add] using h

/-- The backward estimate for the energy and source extended by zero after
the terminal time, expressed as a set integral on the upper half-line. -/
theorem backward_energy_gronwall_zero_extension
    (ht : a ≤ t) (hE : ContinuousOn E (Icc a T))
    (hE₀ : ∀ s ∈ Icc a T, 0 ≤ E s) (hg₀ : ∀ s ∈ Ioo a T, 0 ≤ g s)
    (hg : IntervalIntegrable g volume a T) (hT : E T = 0)
    (hD : ∀ s ∈ Ioo a T, HasDerivAt (fun r ↦ E r ^ 2) (D s) s)
    (hbound : ∀ s ∈ Ioo a T, |D s| ≤ 2 * E s * (C * E s + g s)) :
    (Iic T).indicator E t ≤
      ∫ s in Ioi t, Real.exp (C * (s - t)) * (Iic T).indicator g s := by
  have hint :
      (∫ s in Ioi t, Real.exp (C * (s - t)) * (Iic T).indicator g s) =
        ∫ s in Ioc t T, Real.exp (C * (s - t)) * g s := by
    rw [show (fun s ↦ Real.exp (C * (s - t)) * (Iic T).indicator g s) =
      (Iic T).indicator (fun s ↦ Real.exp (C * (s - t)) * g s) from
        funext fun s ↦
          (indicator_mul_right (i := s) (Iic T) (fun r ↦ Real.exp (C * (r - t))) g).symm,
      MeasureTheory.integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  rw [hint]
  by_cases htT : t ≤ T
  · rw [indicator_of_mem (mem_Iic.mpr htT), ← intervalIntegral.integral_of_le htT]
    exact backward_energy_gronwall ⟨ht, htT⟩ hE hE₀ hg₀ hg hT hD hbound
  · rw [indicator_of_notMem (fun h ↦ htT (mem_Iic.mp h)),
      Ioc_eq_empty_of_le (le_of_not_ge htT), setIntegral_empty]

end NLW
