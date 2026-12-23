module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Ring

/-! # Polynomially weighted moments of pulse differences -/

public section

open Filter MeasureTheory Set

namespace NLW

private theorem integrable_exp_neg_half_abs :
    Integrable (fun T : ℝ => Real.exp (-|T| / 2)) := by
  have hcont : Continuous (fun T : ℝ => Real.exp (T / 2)) := by fun_prop
  have hleft : IntegrableOn (fun T : ℝ => Real.exp (T / 2)) (Iic 0) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (2 : ℝ) 0
      (fun a => (hcont.intervalIntegrable a 0).1) tendsto_id (Eventually.of_forall fun a => ?_)
    have hderiv (T : ℝ) :
        HasDerivAt (fun x : ℝ => 2 * Real.exp (x / 2)) (Real.exp (T / 2)) T := by
      have hd : HasDerivAt (fun x : ℝ => 2 * Real.exp (x / 2))
          (2 * (Real.exp (T / 2) * (1 / 2))) T :=
        ((hasDerivAt_id T).div_const 2).exp.const_mul 2
      convert hd using 1
      ring
    simp_rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun T _ => hderiv T) (hcont.intervalIntegrable a 0), zero_div, Real.exp_zero, mul_one]
    exact sub_le_self _ (mul_nonneg zero_le_two (Real.exp_pos _).le)
  have hright : IntegrableOn (fun T : ℝ => Real.exp (-T / 2)) (Ici 0) := by
    have hpre : (fun T : ℝ => -T) ⁻¹' Iic 0 = Ici 0 := by
      ext T
      simp
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun T : ℝ => Real.exp (T / 2)) (s := Iic 0)
    simpa only [hpre, Function.comp_def] using h.mpr hleft
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  refine ⟨hleft.congr_fun (fun T hT => ?_) measurableSet_Iic,
    (hright.mono_set Ioi_subset_Ici_self).congr_fun (fun T hT => ?_) measurableSet_Ioi⟩
  · rw [abs_of_nonpos (mem_Iic.mp hT), neg_neg]
  · rw [abs_of_nonneg (mem_Ioi.mp hT).le]

/-- Every natural power of one plus the absolute value is integrable against exponential decay. -/
theorem integrable_one_add_abs_pow_mul_exp_neg_abs (n : ℕ) :
    Integrable (fun T : ℝ => (1 + |T|) ^ n * Real.exp (-|T|)) := by
  have hcont : Continuous (fun T : ℝ => (1 + |T|) ^ n * Real.exp (-|T|)) := by
    fun_prop
  apply (integrable_exp_neg_half_abs.const_mul
    ((2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (1 / 2))).mono' hcont.aestronglyMeasurable
  refine ae_of_all _ fun T => ?_
  have hbase : 0 ≤ 1 + |T| := add_nonneg zero_le_one (abs_nonneg T)
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hpow := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp
    ((1 + |T|) / 2) (div_nonneg hbase zero_le_two) n)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hbase _) (Real.exp_pos _).le)]
  calc
    (1 + |T|) ^ n * Real.exp (-|T|) =
        ((1 + |T|) / 2) ^ n * (2 : ℝ) ^ n * Real.exp (-|T|) := by
      rw [← mul_pow, div_mul_cancel₀ _ two_ne_zero]
    _ ≤ (Real.exp ((1 + |T|) / 2) * n.factorial) * (2 : ℝ) ^ n * Real.exp (-|T|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (pow_nonneg zero_le_two _))
        (Real.exp_pos _).le
    _ = ((2 : ℝ) ^ n * n.factorial * Real.exp (1 / 2)) * Real.exp (-|T| / 2) := by
      calc
        _ = ((2 : ℝ) ^ n * n.factorial) *
            (Real.exp ((1 + |T|) / 2) * Real.exp (-|T|)) := by ring
        _ = _ := by
          have hexp : Real.exp ((1 + |T|) / 2) * Real.exp (-|T|) =
              Real.exp (1 / 2) * Real.exp (-|T| / 2) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            ring
          rw [hexp, ← mul_assoc]

/-- A measurable function bounded in absolute value by a constant times a polynomially
weighted exponential is integrable on the real line. -/
theorem integrable_of_abs_le_one_add_abs_pow_mul_exp_neg_abs (n : ℕ) {A : ℝ} {g : ℝ → ℝ}
    (hg : Measurable g)
    (h : ∀ᵐ T ∂(volume : Measure ℝ), |g T| ≤ A * ((1 + |T|) ^ n * Real.exp (-|T|))) :
    Integrable g :=
  ((integrable_one_add_abs_pow_mul_exp_neg_abs n).const_mul A).mono'
    hg.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using h)

/-- Multiplying an exponentially dominated function by a polynomial weight preserves
integrability and bounds its absolute moment by the corresponding exponential moment. -/
theorem integrable_and_integral_weighted_abs_le (j m : ℕ) {A : ℝ} {g : ℝ → ℝ}
    (hg : Measurable g)
    (h : ∀ T, |g T| ≤ A * (1 + |T|) ^ m * Real.exp (-|T|)) :
    Integrable (fun T : ℝ => (1 + |T|) ^ j * |g T|) ∧
      (∫ T : ℝ, (1 + |T|) ^ j * |g T|) ≤
        A * (∫ T : ℝ, (1 + |T|) ^ (j + m) * Real.exp (-|T|)) := by
  have hn (T : ℝ) : 0 ≤ (1 + |T|) ^ j * |g T| :=
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (abs_nonneg T)) _) (abs_nonneg _)
  have hbound (T : ℝ) :
      (1 + |T|) ^ j * |g T| ≤ A * ((1 + |T|) ^ (j + m) * Real.exp (-|T|)) := by
    calc
      _ ≤ (1 + |T|) ^ j * (A * (1 + |T|) ^ m * Real.exp (-|T|)) :=
        mul_le_mul_of_nonneg_left (h T) (pow_nonneg (add_nonneg zero_le_one (abs_nonneg T)) _)
      _ = _ := by rw [pow_add]; ring
  have hmeas : Measurable (fun T : ℝ => (1 + |T|) ^ j * |g T|) := by fun_prop
  have hint := integrable_of_abs_le_one_add_abs_pow_mul_exp_neg_abs (j + m) hmeas
    (ae_of_all _ fun T => by rw [abs_of_nonneg (hn T)]; exact hbound T)
  refine ⟨hint, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono hint ((integrable_one_add_abs_pow_mul_exp_neg_abs (j + m)).const_mul A)
    hbound

/-- At each moment order, the quadratic exponential envelope with leading constant A
gives a bound linear in s, uniformly over continuous g and positive s. -/
theorem exists_integral_weighted_abs_le_mul (j : ℕ) (A : ℝ) :
    ∃ C > 0, ∀ {s : ℝ}, 0 < s → ∀ {g : ℝ → ℝ}, Continuous g →
      (∀ T, |g T| ≤ A * s * (1 + |T|) ^ 2 * Real.exp (-|T|)) →
      (∫ T : ℝ, (1 + |T|) ^ j * |g T|) ≤ C * s := by
  let I := ∫ T : ℝ, (1 + |T|) ^ (j + 2) * Real.exp (-|T|)
  have hI : 0 ≤ I := integral_nonneg fun T =>
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (abs_nonneg T)) _) (Real.exp_pos _).le
  refine ⟨1 + |A| * I, add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (abs_nonneg A) hI), ?_⟩
  intro s hs g hg h
  calc
    _ ≤ A * s * I := (integrable_and_integral_weighted_abs_le j 2 hg.measurable h).2
    _ = (A * I) * s := by ring
    _ ≤ (1 + |A| * I) * s :=
      mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (le_abs_self A) hI).trans (le_add_of_nonneg_left zero_le_one))
        hs.le

/-- The weighted absolute moment bound for the pulse-difference envelope with constant 200. -/
theorem exists_integral_weighted_abs_le_mul_of_le_two_hundred (j : ℕ) :
    ∃ C > 0, ∀ {s : ℝ}, 0 < s → ∀ {g : ℝ → ℝ}, Continuous g →
      (∀ T, |g T| ≤ 200 * s * (1 + |T|) ^ 2 * Real.exp (-|T|)) →
      (∫ T : ℝ, (1 + |T|) ^ j * |g T|) ≤ C * s :=
  exists_integral_weighted_abs_le_mul j 200

end NLW
