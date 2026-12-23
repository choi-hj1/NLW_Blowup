module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two-sided exponential tail integration -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem integrable_comp_abs_of_integrableOn_Ioi {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi (0 : ℝ))) : Integrable (fun t : ℝ => f |t|) := by
  have hright : IntegrableOn (fun t : ℝ => f |t|) (Ioi (0 : ℝ)) :=
    hf.congr_fun (fun t ht => by rw [abs_of_nonneg (mem_Ioi.mp ht).le]) measurableSet_Ioi
  have hleft : IntegrableOn (fun t : ℝ => f |t|) (Iic (0 : ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hneg : MeasurableEmbedding (fun t : ℝ => -t) :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [hneg.integrableOn_map_iff]
    simp only [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hright
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hleft, hright⟩

private theorem exp_neg_abs_div_eight :
    Integrable (fun t : ℝ => Real.exp (-|t| / 8)) ∧
      (∫ t : ℝ, Real.exp (-|t| / 8)) = 16 := by
  have ha : (-1 / 8 : ℝ) < 0 := by norm_num
  have heq (t : ℝ) : -t / 8 = (-1 / 8) * t := by ring
  constructor
  · apply integrable_comp_abs_of_integrableOn_Ioi (f := fun t => Real.exp (-t / 8))
    refine (integrableOn_exp_mul_Ioi ha 0).congr_fun (fun t _ => ?_) measurableSet_Ioi
    exact congrArg Real.exp (heq t).symm
  · rw [integral_comp_abs (f := fun t => Real.exp (-t / 8))]
    have hfun : (fun t : ℝ => Real.exp (-t / 8)) =
        (fun t : ℝ => Real.exp ((-1 / 8) * t)) := funext fun t => congrArg Real.exp (heq t)
    rw [hfun]
    rw [integral_exp_mul_Ioi ha]
    norm_num

private theorem quadratic_mul_exp_neg_abs_div_eight :
    Integrable (fun t : ℝ => (1 + |t|)^2 * Real.exp (-|t| / 8)) ∧
      (∫ t : ℝ, (1 + |t|)^2 * Real.exp (-|t| / 8)) = 2320 := by
  let g (x : ℝ) := -8 * (x^2 + 18 * x + 145) * Real.exp (-(1 / 8 * x))
  have hd (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) :
      HasDerivAt g ((1 + x)^2 * Real.exp (-x / 8)) x := by
    have hx : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hpoly := (((hx.pow 2).add (hx.const_mul 18)).add_const 145).const_mul (-8)
    have he := ((hx.const_mul (1 / 8)).neg).exp
    have heq : -x / 8 = -(1 / 8 * x) := by ring
    rw [heq]
    convert hpoly.mul he using 1
    simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
    ring
  have hlim (n : ℕ) :
      Tendsto (fun x : ℝ => x ^ n * Real.exp (-(1 / 8 * x))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1 / 8) (by norm_num)
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := (((hlim 2).add ((hlim 1).const_mul 18)).add
      ((hlim 0).const_mul 145)).const_mul (-8)
    simp only [mul_zero, add_zero, pow_one, pow_zero, one_mul] at h
    refine h.congr (fun x => ?_)
    dsimp [g]
    ring
  have hn (x : ℝ) (_ : x ∈ Ioi (0 : ℝ)) : 0 ≤ (1 + x)^2 * Real.exp (-x / 8) :=
    mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  constructor
  · exact integrable_comp_abs_of_integrableOn_Ioi
      (integrableOn_Ioi_deriv_of_nonneg' hd hn hg)
  · rw [integral_comp_abs (f := fun t => (1 + t)^2 * Real.exp (-t / 8)),
      integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hg]
    norm_num [g]

private theorem exponential_tail_bound_of_truncated {W : ℝ → ℂ} {C T : ℝ}
    (hC : 0 ≤ C) (hzero : ∀ t : ℝ, T < |t| → W t = 0)
    (hW : ∀ t : ℝ, 64 ≤ |t| → |t| ≤ T → ‖W t‖ ≤ C * Real.exp (-|t| / 8))
    (t : ℝ) (ht : 64 ≤ |t|) : ‖W t‖ ≤ C * Real.exp (-|t| / 8) := by
  by_cases hin : |t| ≤ T
  · exact hW t ht hin
  · rw [hzero t (lt_of_not_ge hin), norm_zero]
    exact mul_nonneg hC (Real.exp_pos _).le

/-- A complex profile with exponential decay on both tails is integrable there.
Its tail mass and the norm of its tail integral are at most sixteen times the envelope constant. -/
theorem exponential_tail_integral_bounds {F : ℝ → ℂ} {C : ℝ}
    (hF : Measurable F) (hC : 0 ≤ C)
    (hbound : ∀ t : ℝ, 64 ≤ |t| → ‖F t‖ ≤ C * Real.exp (-|t| / 8)) :
    IntegrableOn F {t : ℝ | 64 ≤ |t|} ∧
      (∫ t in {t : ℝ | 64 ≤ |t|}, ‖F t‖) ≤ 16 * C ∧
      ‖∫ t in {t : ℝ | 64 ≤ |t|}, F t‖ ≤ 16 * C := by
  have hm : MeasurableSet {t : ℝ | 64 ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hmajor := exp_neg_abs_div_eight.1.const_mul C
  have hle : ∀ᵐ t ∂volume.restrict {t : ℝ | 64 ≤ |t|},
      ‖F t‖ ≤ C * Real.exp (-|t| / 8) :=
    (ae_restrict_mem hm).mono (fun t ht => hbound t ht)
  have hnonneg : ∀ᵐ t ∂(volume : Measure ℝ), 0 ≤ C * Real.exp (-|t| / 8) :=
    ae_of_all _ (fun t => mul_nonneg hC (Real.exp_pos _).le)
  have hi : IntegrableOn F {t : ℝ | 64 ≤ |t|} :=
    hmajor.integrableOn.mono' hF.aestronglyMeasurable hle
  have hmass : (∫ t in {t : ℝ | 64 ≤ |t|}, ‖F t‖) ≤ 16 * C := by
    calc
      _ ≤ ∫ t in {t : ℝ | 64 ≤ |t|}, C * Real.exp (-|t| / 8) :=
        integral_mono_of_nonneg (ae_of_all _ (fun t => norm_nonneg (F t)))
          hmajor.integrableOn hle
      _ ≤ ∫ t : ℝ, C * Real.exp (-|t| / 8) := setIntegral_le_integral hmajor hnonneg
      _ = 16 * C := by rw [integral_const_mul, exp_neg_abs_div_eight.2, mul_comm]
  exact ⟨hi, hmass, (norm_integral_le_integral_norm F).trans hmass⟩

/-- The local comparison of a truncated profile extends to both entire tails.
The exponential envelopes suffice when the local comparison is unavailable. -/
theorem norm_sub_le_on_exponential_tail {W V : ℝ → ℂ} {C s T : ℝ}
    (hC : 0 ≤ C) (hs : 0 < s) (hT : 1 / (2 * s) ≤ T)
    (hzero : ∀ t : ℝ, T < |t| → W t = 0)
    (hW : ∀ t : ℝ, 64 ≤ |t| → |t| ≤ T → ‖W t‖ ≤ C * Real.exp (-|t| / 8))
    (hV : ∀ t : ℝ, 64 ≤ |t| → ‖V t‖ ≤ C * Real.exp (-|t| / 8))
    (hclose : ∀ t : ℝ, 64 ≤ |t| → |t| ≤ T → 4 * s * |t| ≤ 1 →
      ‖W t - V t‖ ≤ C * s * (1 + |t|)^2 * Real.exp (-|t| / 8))
    {t : ℝ} (ht : 64 ≤ |t|) :
    ‖W t - V t‖ ≤ C * s * (1 + |t|)^2 * Real.exp (-|t| / 8) := by
  by_cases hsmall : 4 * s * |t| ≤ 1
  · have hin : |t| ≤ T := by
      apply le_trans _ hT
      apply (le_div_iff₀ (by positivity : 0 < 2 * s)).2
      nlinarith only [hsmall]
    exact hclose t ht hin hsmall
  · have hlarge : 8 * |t| ≤ (1 + |t|)^2 := by
      nlinarith only [ht, sq_nonneg (|t| - 64)]
    have hscale : 2 ≤ s * (1 + |t|)^2 := by
      have hmul := mul_le_mul_of_nonneg_left hlarge hs.le
      nlinarith only [hmul, lt_of_not_ge hsmall]
    calc
      ‖W t - V t‖ ≤ ‖W t‖ + ‖V t‖ := norm_sub_le _ _
      _ ≤ 2 * (C * Real.exp (-|t| / 8)) := by
        rw [two_mul]
        exact add_le_add (exponential_tail_bound_of_truncated hC hzero hW t ht) (hV t ht)
      _ ≤ (s * (1 + |t|)^2) * (C * Real.exp (-|t| / 8)) :=
        mul_le_mul_of_nonneg_right hscale (mul_nonneg hC (Real.exp_pos _).le)
      _ = C * s * (1 + |t|)^2 * Real.exp (-|t| / 8) := by ring

/-- The (L^1) distance and the norm of the difference of the two tail integrals
are bounded by (2320 C s). The same constant covers both ends of the real line. -/
theorem exponential_tail_integral_sub_bounds {W V : ℝ → ℂ} {C s T : ℝ}
    (hmW : Measurable W) (hmV : Measurable V)
    (hC : 0 ≤ C) (hs : 0 < s) (hT : 1 / (2 * s) ≤ T)
    (hzero : ∀ t : ℝ, T < |t| → W t = 0)
    (hW : ∀ t : ℝ, 64 ≤ |t| → |t| ≤ T → ‖W t‖ ≤ C * Real.exp (-|t| / 8))
    (hV : ∀ t : ℝ, 64 ≤ |t| → ‖V t‖ ≤ C * Real.exp (-|t| / 8))
    (hclose : ∀ t : ℝ, 64 ≤ |t| → |t| ≤ T → 4 * s * |t| ≤ 1 →
      ‖W t - V t‖ ≤ C * s * (1 + |t|)^2 * Real.exp (-|t| / 8)) :
    (∫ t in {t : ℝ | 64 ≤ |t|}, ‖W t - V t‖) ≤ 2320 * C * s ∧
      ‖(∫ t in {t : ℝ | 64 ≤ |t|}, W t) - (∫ t in {t : ℝ | 64 ≤ |t|}, V t)‖
        ≤ 2320 * C * s := by
  have hm : MeasurableSet {t : ℝ | 64 ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hiW := (exponential_tail_integral_bounds hmW hC
    (exponential_tail_bound_of_truncated hC hzero hW)).1
  have hiV := (exponential_tail_integral_bounds hmV hC hV).1
  have hmajor := quadratic_mul_exp_neg_abs_div_eight.1.const_mul (C * s)
  have hmass : (∫ t in {t : ℝ | 64 ≤ |t|}, ‖W t - V t‖) ≤ 2320 * C * s := by
    calc
      _ ≤ ∫ t in {t : ℝ | 64 ≤ |t|}, (C * s) * ((1 + |t|)^2 * Real.exp (-|t| / 8)) := by
        refine integral_mono_of_nonneg (ae_of_all _ (fun t => norm_nonneg (W t - V t)))
          hmajor.integrableOn ((ae_restrict_mem hm).mono (fun t ht => ?_))
        simpa only [mul_assoc] using norm_sub_le_on_exponential_tail hC hs hT hzero hW hV hclose ht
      _ ≤ ∫ t : ℝ, (C * s) * ((1 + |t|)^2 * Real.exp (-|t| / 8)) := by
        exact setIntegral_le_integral hmajor (ae_of_all _ (fun t => by positivity))
      _ = 2320 * C * s := by
        rw [integral_const_mul, quadratic_mul_exp_neg_abs_div_eight.2]
        ring
  refine ⟨hmass, ?_⟩
  rw [← integral_sub hiW hiV]
  exact (norm_integral_le_integral_norm (fun t => W t - V t)).trans hmass

end NLW
