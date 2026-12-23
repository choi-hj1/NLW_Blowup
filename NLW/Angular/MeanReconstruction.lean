module

public import NLW.Angular.PrincipalOperator
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import NLW.Angular.ResonantMean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Angular means of wave lattice reconstructions -/

public section

open MeasureTheory Set
open scoped Interval

namespace NLW

/-- The complex-valued angular mean, normalized by the area of two full periods. -/
@[expose] noncomputable def angularMeanComplex (F : ℝ × ℝ → ℂ) : ℂ :=
  (∫ θ₁ in 0..(2 * Real.pi), ∫ θ₂ in 0..(2 * Real.pi), F (θ₁, θ₂)) /
    ((2 * Real.pi : ℝ) : ℂ) ^ 2

private theorem two_pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos

private theorem interval_integral_tsum_of_bound {ι : Type*} [Countable ι]
    {F : ι → ℝ → ℂ} {c : ι → ℝ} (hc : Summable c) (hF : ∀ i, Continuous (F i))
    (hbound : ∀ i t, ‖F i t‖ ≤ c i) :
    (∫ t in 0..(2 * Real.pi), ∑' i, F i t) =
      ∑' i, ∫ t in 0..(2 * Real.pi), F i t := by
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  have h := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))) (F := F)
    (f := fun t ↦ ∑' i, F i t) (fun i _ ↦ c i)
    (fun i ↦ (hF i).aestronglyMeasurable)
    (fun i ↦ Filter.Eventually.of_forall (hbound i))
    (Filter.Eventually.of_forall fun _ ↦ hc) (integrable_const (∑' i, c i))
    (Filter.Eventually.of_forall fun t ↦ (hc.of_norm_bounded (fun i ↦ hbound i t)).hasSum)
  exact h.tsum_eq.symm

/-- A summable uniform norm bound permits termwise integration in both angles. -/
theorem angular_mean_complex_tsum {ι : Type*} [Countable ι] {F : ι → ℝ × ℝ → ℂ}
    {c : ι → ℝ} (hc : Summable c) (hF : ∀ i, Continuous (F i))
    (hbound : ∀ i θ, ‖F i θ‖ ≤ c i) :
    angularMeanComplex (fun θ ↦ ∑' i, F i θ) = ∑' i, angularMeanComplex (F i) := by
  have hin (i : ι) : Continuous (fun θ₁ ↦ ∫ θ₂ in 0..(2 * Real.pi), F i (θ₁, θ₂)) := by
    simpa only [intervalIntegral.integral_of_le two_pi_pos.le, integral_Icc_eq_integral_Ioc]
      using continuous_parametric_integral_of_continuous (μ := volume)
        (f := fun θ₁ θ₂ ↦ F i (θ₁, θ₂)) (hF i)
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))
  have hinBound (i : ι) (θ₁ : ℝ) :
      ‖∫ θ₂ in 0..(2 * Real.pi), F i (θ₁, θ₂)‖ ≤ c i * (2 * Real.pi) := by
    simpa only [sub_zero, abs_of_pos two_pi_pos] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun θ₂ ↦ F i (θ₁, θ₂)) (a := 0) (b := 2 * Real.pi)
        (fun θ₂ _ ↦ hbound i (θ₁, θ₂)))
  simp only [angularMeanComplex, tsum_div_const]
  simp_rw [fun θ₁ ↦ interval_integral_tsum_of_bound (F := fun i θ₂ ↦ F i (θ₁, θ₂)) hc
    (fun i ↦ (hF i).comp (continuous_const.prodMk continuous_id))
    (fun i θ₂ ↦ hbound i (θ₁, θ₂))]
  rw [interval_integral_tsum_of_bound (hc.mul_right (2 * Real.pi)) hin hinBound]

private theorem integral_integer_wave (k : ℤ) :
    (∫ t in 0..(2 * Real.pi), Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    rw [ite_eq_right hk, integral_exp_mul_complex (mul_ne_zero hk' Complex.I_ne_zero)]
    have hphase : (k : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    simp only [hphase, Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, zero_div]

private theorem angular_mean_complex_mul_lattice_char (d : ℕ) (θ : ℝ × ℝ) (x : ℝ)
    (m : WaveLattice) (z : ℂ) :
    angularMeanComplex (fun α ↦ z * latticeChar d α x m) =
      (if m.1 = 0 then z else 0) * latticeChar d θ x m := by
  have hfactor (a b : ℝ) :
      z * latticeChar d (a, b) x m =
        (z * latticeChar d (0, 0) x m * Complex.exp ((m.1.1 : ℂ) * Complex.I * (a : ℂ))) *
          Complex.exp ((m.1.2 : ℂ) * Complex.I * (b : ℂ)) := by
    have hphase :
        (↑((m.1.1 : ℝ) * a + (m.1.2 : ℝ) * b - (quadValue m.2 / (d : ℝ)) * x) : ℂ) *
          Complex.I =
        (↑((m.1.1 : ℝ) * 0 + (m.1.2 : ℝ) * 0 - (quadValue m.2 / (d : ℝ)) * x) : ℂ) *
          Complex.I + ((m.1.1 : ℂ) * Complex.I * (a : ℂ) +
            (m.1.2 : ℂ) * Complex.I * (b : ℂ)) := by
      push_cast
      ring
    simp only [latticeChar, hphase, Complex.exp_add, mul_assoc]
  have hin (a : ℝ) :
      (∫ b in 0..(2 * Real.pi), z * latticeChar d (a, b) x m) =
        (z * latticeChar d (0, 0) x m * Complex.exp ((m.1.1 : ℂ) * Complex.I * (a : ℂ))) *
          (if m.1.2 = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) := by
    rw [funext (hfactor a), intervalIntegral.integral_const_mul, integral_integer_wave]
  simp only [angularMeanComplex, hin]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, integral_integer_wave]
  by_cases hm : m.1 = 0
  · have h₁ : m.1.1 = 0 := congrArg Prod.fst hm
    have h₂ : m.1.2 = 0 := congrArg Prod.snd hm
    have hchar : latticeChar d (0, 0) x m = latticeChar d θ x m := by
      simp only [latticeChar, h₁, h₂, Int.cast_zero, zero_mul, add_zero]
    have hperiod : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr two_pi_pos.ne'
    rw [ite_eq_left h₁, ite_eq_left h₂, ite_eq_left hm, ← hchar]
    exact (div_eq_iff (pow_ne_zero _ hperiod)).mpr (by ring)
  · by_cases h₁ : m.1.1 = 0
    · have h₂ : m.1.2 ≠ 0 := fun h ↦ hm (Prod.ext h₁ h)
      simp only [ite_eq_right h₂, ite_eq_right hm, mul_zero, zero_mul, zero_div]
    · simp only [ite_eq_right h₁, ite_eq_right hm, mul_zero, zero_mul, zero_div]

/-- The normalized double integral of a rapid reconstruction retains exactly the
coefficients with zero angular label, at any axial coordinate. -/
theorem angular_mean_complex_lattice_reconstruct {f : WaveLattice → ℂ} (hf : RapidLattice f)
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    angularMeanComplex (fun α ↦ latticeReconstruct d f α x) =
      latticeReconstruct d (fun m ↦ if m.1 = 0 then f m else 0) θ x := by
  simp only [latticeReconstruct, latticeSeries]
  rw [angular_mean_complex_tsum (F := fun m α ↦ f m * latticeChar d α x m) hf.summable_norm
    (fun m ↦ continuous_const.mul ((contDiff_lattice_char d m).continuous.comp
      (continuous_id.prodMk continuous_const)))
    (fun m α ↦ by rw [Complex.norm_mul, norm_lattice_char, mul_one])]
  exact tsum_congr fun m ↦ angular_mean_complex_mul_lattice_char d θ x m (f m)

/-- For rapid families supported on nonzero angular resonances, the normalized angular
mean of the product is the joint zero coefficient of their convolution for every `x`. -/
theorem angular_mean_complex_lattice_reconstruct_mul_of_resonant_support
    {P d Λ : ℕ} (hP : 0 < P) (hd : 0 < d) {f g : WaveLattice → ℂ}
    (hf : RapidLattice f) (hg : RapidLattice g)
    (hfAngular : ∀ m, m.1 = 0 → f m = 0) (hgAngular : ∀ m, m.1 = 0 → g m = 0)
    (hfRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → f m = 0)
    (hgRes : ∀ m, latticeInwardSymbol P d Λ m ≠ 0 → g m = 0) (x : ℝ) :
    angularMeanComplex (fun θ ↦ latticeReconstruct d f θ x * latticeReconstruct d g θ x) =
      latticeConv f g 0 := by
  have hprod (θ : ℝ × ℝ) :
      latticeReconstruct d f θ x * latticeReconstruct d g θ x =
        latticeReconstruct d (latticeConv f g) θ x :=
    (lattice_series_lattice_conv d θ x hf hg).symm
  have hconv : RapidLattice (latticeConv f g) :=
    fun j ↦ summable_weighted_norm_lattice_conv (hf j) (hg j)
  simp_rw [hprod]
  rw [angular_mean_complex_lattice_reconstruct hconv d (0, 0) x, latticeReconstruct,
    latticeSeries, tsum_eq_single (0 : WaveLattice)]
  · rw [ite_eq_left (show (0 : WaveLattice).1 = 0 from rfl), lattice_char_zero, mul_one]
  · intro m hm
    by_cases ha : m.1 = 0
    · have hr : m.2 ≠ 0 := fun h ↦ hm (Prod.ext ha h)
      rw [ite_eq_left ha,
        lattice_conv_eq_zero_of_resonant_support_of_fst_eq_zero hP hd
          hfAngular hgAngular hfRes hgRes ha hr, zero_mul]
    · rw [ite_eq_right ha, zero_mul]

end NLW
