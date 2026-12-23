module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring

/-! # Leibniz differentiation for a variable endpoint -/

public section

open Asymptotics Filter Function MeasureTheory Set
open scoped Topology

namespace NLW

private theorem hasDerivAt_parametric_setIntegral {f D : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (hD : Continuous (uncurry D))
    (h : ∀ t s, HasDerivAt (f · s) (D t s) t) (a b t : ℝ) :
    HasDerivAt (fun r => ∫ s in Ioc a b, f r s) (∫ s in Ioc a b, D t s) t := by
  have hderiv (r s : ℝ) : fderiv ℝ (f · s) r = ContinuousLinearMap.toSpanSingleton ℝ (D r s) :=
    (h r s).hasFDerivAt.fderiv
  have hcont : Continuous (fun z : ℝ × ℝ => fderiv ℝ (f · z.2) z.1) := by
    simp_rw [hderiv]
    exact (ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.comp hD
  have hd := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := (volume : Measure ℝ)) (F := f) (x₀ := t) (u := univ)
    (k := Icc a b) (s := Ioc a b) univ_mem
    isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne Ioc_subset_Icc_self
    hf.continuousOn (fun s _ r _ => (h r s).differentiableAt.differentiableWithinAt)
    hcont.continuousOn
  have hi : IntegrableOn (fun s => fderiv ℝ (f · s) t) (Ioc a b) volume :=
    (((hcont.comp (Continuous.prodMk_right t)).continuousOn).integrableOn_compact
      (μ := volume) isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hd' := hd.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hi 1] at hd'
  simpa only [hderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul] using hd'

private theorem hasDerivAt_parametric_intervalIntegral {f D : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (hD : Continuous (uncurry D))
    (h : ∀ t s, HasDerivAt (f · s) (D t s) t) (a b t : ℝ) :
    HasDerivAt (fun r => ∫ s in a..b, f r s) (∫ s in a..b, D t s) t := by
  unfold intervalIntegral
  exact (hasDerivAt_parametric_setIntegral hf hD h a b t).fun_sub
    (hasDerivAt_parametric_setIntegral hf hD h b a t)

private theorem hasDerivAt_sub_mul_of_continuousAt {G : ℝ → ℝ} {t : ℝ}
    (hG : ContinuousAt G t) : HasDerivAt (fun r => (r - t) * G r) (G t) t := by
  rw [hasDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hG.tendsto) ε hε] with r hr
  have herr : (r - t) * G r - (t - t) * G t - (r - t) • G t =
      (G r - G t) * (r - t) := by
    simp only [smul_eq_mul, sub_self, zero_mul, sub_zero]
    ring
  rw [herr, norm_mul]
  exact mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hr.le) (norm_nonneg _)

private theorem hasDerivAt_moving_short_interval {f : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in t..r, f r s) (f t t) t := by
  let G : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..1, f r ((r - t) * s + t)
  have hc : Continuous (uncurry fun r s => f r ((r - t) * s + t)) :=
    hf.comp (continuous_fst.prodMk
      (((continuous_fst.sub continuous_const).mul continuous_snd).add continuous_const))
  have hG : Continuous G := by
    unfold G
    simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (μ := volume) hc isCompact_Icc
  have hdiag : G t = f t t := by
    simp only [G, sub_self, zero_mul, zero_add, intervalIntegral.integral_const, sub_zero, one_smul]
  have hchange : (fun r => (r - t) * G r) = fun r => ∫ s in t..r, f r s := by
    funext r
    simpa only [G, smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] using
      intervalIntegral.smul_integral_comp_mul_add (f r) (a := (0 : ℝ)) (b := 1) (r - t) t
  rw [← hdiag, ← hchange]
  exact hasDerivAt_sub_mul_of_continuousAt hG.continuousAt

/-- The derivative of a parameter-dependent interval integral with moving upper
endpoint includes the diagonal value of the integrand. The intervals are oriented. -/
theorem hasDerivAt_integral_variable_upper {f D : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (hD : Continuous (uncurry D))
    (h : ∀ t s, HasDerivAt (f · s) (D t s) t) (t : ℝ) :
    HasDerivAt (fun r => ∫ s in (0 : ℝ)..r, f r s)
      (f t t + ∫ s in (0 : ℝ)..t, D t s) t := by
  have hfixed := hasDerivAt_parametric_intervalIntegral hf hD h 0 t t
  have hshort := hasDerivAt_moving_short_interval hf t
  have hsplit : (fun r => (∫ s in (0 : ℝ)..t, f r s) + ∫ s in t..r, f r s) =
      fun r => ∫ s in (0 : ℝ)..r, f r s := by
    funext r
    have hrow : Continuous (f r) := hf.comp (Continuous.prodMk_right r)
    exact intervalIntegral.integral_add_adjacent_intervals
      (hrow.intervalIntegrable 0 t) (hrow.intervalIntegrable t r)
  have hd := hfixed.fun_add hshort
  rw [hsplit, add_comm] at hd
  exact hd

/-- If the integrand vanishes on the diagonal, a second differentiation adds
only the diagonal value of its first parameter derivative and the integral of
its second parameter derivative. -/
theorem hasDerivAt_deriv_integral_variable_upper_of_diagonal_zero {f D E : ℝ → ℝ → ℝ}
    (hf : Continuous (uncurry f)) (hD : Continuous (uncurry D))
    (hE : Continuous (uncurry E)) (h : ∀ t s, HasDerivAt (f · s) (D t s) t)
    (h' : ∀ t s, HasDerivAt (D · s) (E t s) t) (hzero : ∀ t, f t t = 0) (t : ℝ) :
    HasDerivAt (deriv (fun r => ∫ s in (0 : ℝ)..r, f r s))
      (D t t + ∫ s in (0 : ℝ)..t, E t s) t := by
  have hfirst : deriv (fun r => ∫ s in (0 : ℝ)..r, f r s) =
      fun r => ∫ s in (0 : ℝ)..r, D r s := by
    funext r
    rw [(hasDerivAt_integral_variable_upper hf hD h r).deriv, hzero, zero_add]
  rw [hfirst]
  exact hasDerivAt_integral_variable_upper hD hE h' t

end NLW
