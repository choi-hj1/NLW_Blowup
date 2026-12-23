module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Current and virial identities for the Hill system

For the scaled phase variables `X' = k Y` and `Y' = -(k + V / k) X`, the imaginary part of `conj X *
Y` is the conserved current. Its real part gives the interval-integral identities of Lemma A.6, also
for finite families.
-/

public section

open scoped BigOperators ComplexConjugate

namespace NLW

variable {X Y : ℝ → ℂ} {V : ℝ → ℝ} {k a b t : ℝ}

/-- The derivative of the Hill cross product is real, with the indicated kinetic
and potential contributions. -/
theorem hasDerivAt_hill_cross_product
    (hX : HasDerivAt X ((k : ℂ) * Y t) t)
    (hY : HasDerivAt Y (-(↑(k + V t / k) : ℂ) * X t) t) :
    HasDerivAt (fun x => conj (X x) * Y x)
      (↑(k * ‖Y t‖ ^ 2 - (k + V t / k) * ‖X t‖ ^ 2) : ℂ) t := by
  have hConj : HasDerivAt (fun x => conj (X x)) (conj ((k : ℂ) * Y t)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hX
  convert hConj.fun_mul hY using 1
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, map_mul, Complex.conj_ofReal,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  ring

/-- The derivative of the Hill current `Im (conj X * Y)` vanishes pointwise. -/
theorem hasDerivAt_hill_current
    (hX : HasDerivAt X ((k : ℂ) * Y t) t)
    (hY : HasDerivAt Y (-(↑(k + V t / k) : ℂ) * X t) t) :
    HasDerivAt (fun x => (conj (X x) * Y x).im) 0 t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_hill_cross_product hX hY)

/-- The Hill current takes the same value at any two times. -/
theorem hill_current_eq
    (hX : ∀ x, HasDerivAt X ((k : ℂ) * Y x) x)
    (hY : ∀ x, HasDerivAt Y (-(↑(k + V x / k) : ℂ) * X x) x) (s t : ℝ) :
    (conj (X s) * Y s).im = (conj (X t) * Y t).im := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_hill_current (hX x) (hY x))
    (continuous_const.intervalIntegrable s t)
  rw [intervalIntegral.integral_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

private theorem hasDerivAt_re_hill_cross_product (hk : k ≠ 0)
    (hX : HasDerivAt X ((k : ℂ) * Y t) t)
    (hY : HasDerivAt Y (-(↑(k + V t / k) : ℂ) * X t) t) :
    HasDerivAt (fun x => (conj (X x) * Y x).re)
      (k * (‖Y t‖ ^ 2 - (1 + V t / k ^ 2) * ‖X t‖ ^ 2)) t := by
  have h : HasDerivAt (fun x => (conj (X x) * Y x).re)
      (k * ‖Y t‖ ^ 2 - (k + V t / k) * ‖X t‖ ^ 2) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_hill_cross_product hX hY)
  convert h using 1
  field_simp [hk]

/-- The Hill virial and signed quadratic identities for a finite family with the
same potential and frequency. Only the summed cross product must match at the
endpoints. The interval integral uses its usual orientation. -/
theorem hill_virial_integrals_sum {ι : Type*} (S : Finset ι) {X Y : ι → ℝ → ℂ}
    (hk : 0 < k) (hV : ContinuousOn V (Set.uIcc a b))
    (hX : ∀ i ∈ S, ∀ x ∈ Set.uIcc a b, HasDerivAt (X i) ((k : ℂ) * Y i x) x)
    (hY : ∀ i ∈ S, ∀ x ∈ Set.uIcc a b,
      HasDerivAt (Y i) (-(↑(k + V x / k) : ℂ) * X i x) x)
    (hEnd : (∑ i ∈ S, conj (X i a) * Y i a) = ∑ i ∈ S, conj (X i b) * Y i b) :
    ((∫ x in a..b, ∑ i ∈ S, ‖Y i x‖ ^ 2) =
      (∫ x in a..b, ∑ i ∈ S, (1 + V x / k ^ 2) * ‖X i x‖ ^ 2)) ∧
    ((∫ x in a..b, ∑ i ∈ S, (1 / 2 : ℝ) * ((1 - V x / k ^ 2) * ‖X i x‖ ^ 2 + ‖Y i x‖ ^ 2)) =
      (∫ x in a..b, ∑ i ∈ S, ‖X i x‖ ^ 2)) := by
  let kinetic (x : ℝ) : ℝ := ∑ i ∈ S, ‖Y i x‖ ^ 2
  let weighted (x : ℝ) : ℝ := ∑ i ∈ S, (1 + V x / k ^ 2) * ‖X i x‖ ^ 2
  let position (x : ℝ) : ℝ := ∑ i ∈ S, ‖X i x‖ ^ 2
  let cross (x : ℝ) : ℝ := ∑ i ∈ S, (conj (X i x) * Y i x).re
  have hPosition i hi : ContinuousOn (fun x => ‖X i x‖ ^ 2) (Set.uIcc a b) :=
    (HasDerivAt.continuousOn (hX i hi)).norm.pow 2
  have hKinetic : ContinuousOn kinetic (Set.uIcc a b) :=
    continuousOn_finsetSum S (fun i hi => (HasDerivAt.continuousOn (hY i hi)).norm.pow 2)
  have hWeight : ContinuousOn (fun x => 1 + V x / k ^ 2) (Set.uIcc a b) :=
    continuousOn_const.add (hV.div_const _)
  have hWeighted : ContinuousOn weighted (Set.uIcc a b) :=
    continuousOn_finsetSum S (fun i hi => hWeight.mul (hPosition i hi))
  have hEndRe : cross a = cross b := by
    simpa only [cross, Complex.re_sum] using congrArg Complex.re hEnd
  have hDeriv x (hx : x ∈ Set.uIcc a b) :
      HasDerivAt cross (k * (kinetic x - weighted x)) x := by
    have h := HasDerivAt.fun_sum (u := S) (fun i hi =>
      hasDerivAt_re_hill_cross_product hk.ne' (hX i hi x hx) (hY i hi x hx))
    simpa only [cross, kinetic, weighted, ← Finset.sum_sub_distrib, Finset.mul_sum] using h
  have hDiff : IntervalIntegrable (fun x => kinetic x - weighted x) MeasureTheory.volume a b :=
    (hKinetic.sub hWeighted).intervalIntegrable
  have hZero : (∫ x in a..b, k * (kinetic x - weighted x)) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hDiff.const_mul k),
      hEndRe, sub_self]
  rw [intervalIntegral.integral_const_mul] at hZero
  have hVirial : (∫ x in a..b, kinetic x - weighted x) = 0 :=
    (mul_eq_zero.mp hZero).resolve_left hk.ne'
  refine ⟨sub_eq_zero.mp ((intervalIntegral.integral_sub
    hKinetic.intervalIntegrable hWeighted.intervalIntegrable).symm.trans hVirial), ?_⟩
  have hPositionIntegral : IntervalIntegrable position MeasureTheory.volume a b :=
    (continuousOn_finsetSum S hPosition).intervalIntegrable
  calc
    (∫ x in a..b, ∑ i ∈ S, (1 / 2 : ℝ) * ((1 - V x / k ^ 2) * ‖X i x‖ ^ 2 + ‖Y i x‖ ^ 2)) =
        ∫ x in a..b, position x + (1 / 2 : ℝ) * (kinetic x - weighted x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [position, kinetic, weighted, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = ∫ x in a..b, ∑ i ∈ S, ‖X i x‖ ^ 2 := by
      change _ = ∫ x in a..b, position x
      rw [intervalIntegral.integral_add hPositionIntegral (hDiff.const_mul _),
        intervalIntegral.integral_const_mul, hVirial, mul_zero, add_zero]

/-- If the Hill cross product agrees at the endpoints, the integrated kinetic term
equals the integrated weighted position term. -/
theorem hill_virial_integral (hk : 0 < k) (hV : ContinuousOn V (Set.uIcc a b))
    (hX : ∀ x ∈ Set.uIcc a b, HasDerivAt X ((k : ℂ) * Y x) x)
    (hY : ∀ x ∈ Set.uIcc a b, HasDerivAt Y (-(↑(k + V x / k) : ℂ) * X x) x)
    (hEnd : conj (X a) * Y a = conj (X b) * Y b) :
    (∫ x in a..b, ‖Y x‖ ^ 2) = ∫ x in a..b, (1 + V x / k ^ 2) * ‖X x‖ ^ 2 := by
  simpa only [Finset.sum_singleton] using
    (hill_virial_integrals_sum {()} (X := fun _ => X) (Y := fun _ => Y)
      hk hV (fun _ _ => hX) (fun _ _ => hY) (by simpa only [Finset.sum_singleton])).1

/-- Under the same endpoint condition, the integral of the signed quadratic form of Lemma A.6 equals
the integral of the squared position norm. -/
theorem hill_signed_quadratic_integral (hk : 0 < k) (hV : ContinuousOn V (Set.uIcc a b))
    (hX : ∀ x ∈ Set.uIcc a b, HasDerivAt X ((k : ℂ) * Y x) x)
    (hY : ∀ x ∈ Set.uIcc a b, HasDerivAt Y (-(↑(k + V x / k) : ℂ) * X x) x)
    (hEnd : conj (X a) * Y a = conj (X b) * Y b) :
    (∫ x in a..b, (1 / 2 : ℝ) * ((1 - V x / k ^ 2) * ‖X x‖ ^ 2 + ‖Y x‖ ^ 2)) =
      ∫ x in a..b, ‖X x‖ ^ 2 := by
  simpa only [Finset.sum_singleton] using
    (hill_virial_integrals_sum {()} (X := fun _ => X) (Y := fun _ => Y)
      hk hV (fun _ _ => hX) (fun _ _ => hY) (by simpa only [Finset.sum_singleton])).2

end NLW
