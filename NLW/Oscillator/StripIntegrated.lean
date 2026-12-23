module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import NLW.Oscillator.TailIntegration
import NLW.Oscillator.TailLimiting
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrated bounds outside the central strip interval -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private theorem quadratic_tail_envelope :
    IntegrableOn (fun t : ℝ => 800 * (1 + |t|) ^ 2 * Real.exp (-|t| / 8))
      {t : ℝ | 64 ≤ |t|} ∧
    (∫ t in {t : ℝ | 64 ≤ |t|}, 800 * (1 + |t|) ^ 2 * Real.exp (-|t| / 8)) =
      69030400 * Real.exp (-8) := by
  let f (x : ℝ) := 800 * (1 + x) ^ 2 * Real.exp (-x / 8)
  let g (x : ℝ) := -6400 * (x ^ 2 + 18 * x + 145) * Real.exp (-(1 / 8 * x))
  have hd (x : ℝ) (_ : x ∈ Ici (64 : ℝ)) : HasDerivAt g (f x) x := by
    have hx : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hp := (((hx.pow 2).add (hx.const_mul 18)).add_const 145).const_mul (-6400)
    have he := ((hx.const_mul (1 / 8)).neg).exp
    dsimp [f]
    rw [show -x / 8 = -(1 / 8 * x) by ring]
    convert hp.mul he using 1
    simp only [Pi.neg_apply, Pi.add_apply, Pi.pow_apply]
    ring
  have hlim (n : ℕ) :
      Tendsto (fun x : ℝ => x ^ n * Real.exp (-(1 / 8 * x))) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, neg_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (1 / 8) (by norm_num)
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := (((hlim 2).add ((hlim 1).const_mul 18)).add
      ((hlim 0).const_mul 145)).const_mul (-6400)
    simp only [mul_zero, add_zero, pow_one, pow_zero, one_mul] at h
    refine h.congr (fun x => ?_)
    dsimp [g]
    ring
  have hn (x : ℝ) (_ : x ∈ Ioi (64 : ℝ)) : 0 ≤ f x := by dsimp [f]; positivity
  have hi : IntegrableOn f (Ici (64 : ℝ)) :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_Ioi_deriv_of_nonneg' hd hn hg)
  have hm : MeasurableSet {t : ℝ | 64 ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hsplit : {t : ℝ | 64 ≤ |t|} = Iic (-64) ∪ Ici 64 := by
    ext t
    change (64 ≤ |t|) ↔ (t ≤ -64 ∨ 64 ≤ t)
    rw [le_abs, or_comm]
    exact or_congr (by constructor <;> intro h <;> linarith only [h]) Iff.rfl
  constructor
  · change IntegrableOn (fun t : ℝ => f |t|) _
    rw [hsplit, integrableOn_union]
    refine ⟨?_, hi.congr_fun (fun t ht => ?_) measurableSet_Ici⟩
    · rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
      have hneg : MeasurableEmbedding (fun t : ℝ => -t) :=
        (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
      rw [hneg.integrableOn_map_iff]
      simp only [Function.comp_def, neg_preimage, neg_Iic, neg_neg]
      exact hi.congr_fun (fun t ht => by
        rw [abs_neg, abs_of_nonneg ((show (0 : ℝ) ≤ 64 by norm_num).trans (mem_Ici.mp ht))]) measurableSet_Ici
    · rw [abs_of_nonneg ((show (0 : ℝ) ≤ 64 by norm_num).trans (mem_Ici.mp ht))]
  · change (∫ t in {t : ℝ | 64 ≤ |t|}, f |t|) = _
    rw [← integral_indicator hm]
    change (∫ t : ℝ, (Ici (64 : ℝ)).indicator f |t|) = _
    rw [integral_comp_abs, integral_indicator measurableSet_Ici, Measure.restrict_restrict
      measurableSet_Ici, inter_eq_left.mpr (show Ici (64 : ℝ) ⊆ Ioi 0 from fun t ht =>
        (show (0 : ℝ) < 64 by norm_num).trans_le (mem_Ici.mp ht)), integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hg]
    norm_num [g]
    ring

private theorem strip_integral_bounds_of_outer {F : ℝ → ℂ} {r B C : ℝ}
    (hr : r ≤ 64) (hF : Measurable F)
    (hcompact : ∀ t : ℝ, r ≤ |t| → |t| ≤ 64 → ‖F t‖ ≤ B)
    (houter : IntegrableOn F {t : ℝ | 64 ≤ |t|})
    (hmass : (∫ t in {t : ℝ | 64 ≤ |t|}, ‖F t‖) ≤ C) :
    IntegrableOn F {t : ℝ | r ≤ |t|} ∧
      (∫ t in {t : ℝ | r ≤ |t|}, ‖F t‖) ≤ 128 * B + C := by
  let K := {t : ℝ | r ≤ |t| ∧ |t| < 64}
  let T := {t : ℝ | 64 ≤ |t|}
  have hK : MeasurableSet K :=
    (measurableSet_le measurable_const continuous_abs.measurable).inter
      (measurableSet_lt continuous_abs.measurable measurable_const)
  have hT : MeasurableSet T := measurableSet_le measurable_const continuous_abs.measurable
  have hKT : Disjoint K T := disjoint_left.mpr fun _ hk ht => (not_lt_of_ge ht) hk.2
  have hunion : {t : ℝ | r ≤ |t|} = K ∪ T := by
    ext t
    change (r ≤ |t|) ↔ (r ≤ |t| ∧ |t| < 64) ∨ 64 ≤ |t|
    exact ⟨fun ht => (lt_or_ge |t| 64).imp (And.intro ht) id,
      fun ht => ht.elim And.left (hr.trans ·)⟩
  have hsub : K ⊆ Icc (-64 : ℝ) 64 := fun _ ht => abs_le.mp ht.2.le
  have hconst : IntegrableOn (fun _ : ℝ => B) (Icc (-64 : ℝ) 64) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hle : ∀ᵐ t ∂volume.restrict K, ‖F t‖ ≤ B :=
    (ae_restrict_mem hK).mono fun t ht => hcompact t ht.1 ht.2.le
  have hiK : IntegrableOn F K := (hconst.mono_set hsub).mono' hF.aestronglyMeasurable hle
  have hB : 0 ≤ B := (norm_nonneg (F 64)).trans (hcompact 64
    (by rwa [abs_of_nonneg (by norm_num)]) (by norm_num))
  have hsmall : (∫ t in K, B) ≤ 128 * B := by
    calc
      _ ≤ ∫ _ in Icc (-64 : ℝ) 64, B :=
        setIntegral_mono_set hconst (ae_of_all _ (fun _ => hB)) hsub.eventuallySubset
      _ = _ := by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc]
        norm_num
  rw [hunion]
  refine ⟨hiK.union houter, ?_⟩
  rw [setIntegral_union hKT hT hiK.norm houter.norm]
  exact add_le_add ((integral_mono_ae hiK.norm (hconst.mono_set hsub) hle).trans hsmall) hmass

/-- A compact bound and a quadratic-exponential outer bound give a uniform two-sided tail mass. -/
theorem strip_tail_integral_bounds {F : ℝ → ℂ} {r B : ℝ}
    (hr : r ≤ 64) (hF : Measurable F)
    (hcompact : ∀ t : ℝ, r ≤ |t| → |t| ≤ 64 → ‖F t‖ ≤ B)
    (houter : ∀ t : ℝ, 64 ≤ |t| →
      ‖F t‖ ≤ 800 * (1 + |t|) ^ 2 * Real.exp (-|t| / 8)) :
    IntegrableOn F {t : ℝ | r ≤ |t|} ∧
      (∫ t in {t : ℝ | r ≤ |t|}, ‖F t‖) ≤ 128 * B + 69030400 * Real.exp (-8) := by
  have hm : MeasurableSet {t : ℝ | 64 ≤ |t|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hle := (ae_restrict_mem (μ := (volume : Measure ℝ)) hm).mono fun t ht => houter t ht
  have hi := quadratic_tail_envelope.1.mono' hF.aestronglyMeasurable hle
  apply strip_integral_bounds_of_outer hr hF hcompact hi
  rw [← quadratic_tail_envelope.2]
  exact integral_mono_ae hi.norm quadratic_tail_envelope.1 hle

/-- The same tail bound holds on the complement of the closed central interval. -/
theorem integrableOn_compl_Icc_and_integral_norm_le {F : ℝ → ℂ} {r C : ℝ}
    (hF : IntegrableOn F {t : ℝ | r ≤ |t|})
    (hFbound : (∫ t in {t : ℝ | r ≤ |t|}, ‖F t‖) ≤ C) :
    IntegrableOn F (Icc (-r) r)ᶜ ∧ (∫ t in (Icc (-r) r)ᶜ, ‖F t‖) ≤ C := by
  have hsub : (Icc (-r) r)ᶜ ⊆ {t : ℝ | r ≤ |t|} := fun _ ht =>
    (lt_of_not_ge fun h => ht (abs_le.mp h)).le
  exact ⟨hF.mono_set hsub, (setIntegral_mono_set hF.norm
    (ae_of_all _ (fun _ => norm_nonneg _)) hsub.eventuallySubset).trans hFbound⟩

/-- Pre-division bounds proportional to a positive parameter give a uniform
mass bound for the difference quotient of two translated slices. -/
theorem strip_tail_sub_div_integral_bounds {Fs F₀ : ℝ → ℂ} {r B s : ℝ}
    (hr : r ≤ 64) (hs : 0 < s) (hFs : Measurable Fs) (hF₀ : Measurable F₀)
    (hcompact : ∀ t : ℝ, r ≤ |t| → |t| ≤ 64 → ‖Fs t - F₀ t‖ ≤ B * s)
    (houter : ∀ t : ℝ, 64 ≤ |t| →
      ‖Fs t - F₀ t‖ ≤ 800 * s * (1 + |t|) ^ 2 * Real.exp (-|t| / 8)) :
    IntegrableOn (fun t => (Fs t - F₀ t) / (s : ℂ)) {t : ℝ | r ≤ |t|} ∧
      (∫ t in {t : ℝ | r ≤ |t|}, ‖(Fs t - F₀ t) / (s : ℂ)‖) ≤
        128 * B + 69030400 * Real.exp (-8) := by
  apply strip_tail_integral_bounds hr ((hFs.sub hF₀).div_const (s : ℂ))
  · intro t hrt ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs]
    exact hcompact t hrt ht
  · intro t ht
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs]
    calc
      _ ≤ 800 * s * (1 + |t|) ^ 2 * Real.exp (-|t| / 8) := houter t ht
      _ = _ := by ring

private theorem sq_norm_cosh_real_add_imag (t y : ℝ) :
    ‖Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 =
      Real.sinh t ^ 2 + Real.cos y ^ 2 := by
  rw [Complex.sq_norm, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, sub_zero,
    add_zero, zero_add]
  linear_combination Real.sinh t ^ 2 * Real.sin_sq_add_cos_sq y +
    Real.cos y ^ 2 * Real.cosh_sq_sub_sinh_sq t

/-- The limiting strip potential has uniformly bounded tail mass at every real height,
including the closed strip from zero to the first pole height. -/
theorem strip_limiting_potential_integral_bounds {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (y : ℝ) :
    IntegrableOn (fun t : ℝ => (2 : ℂ) / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2)
      (Icc (-r) r)ᶜ ∧
    (∫ t in (Icc (-r) r)ᶜ, ‖(2 : ℂ) / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2‖) ≤
      128 * (2 / r ^ 2) + 32 := by
  let V (t : ℝ) := (2 : ℂ) / Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I) ^ 2
  have hV : Measurable V := by
    dsimp only [V]
    exact measurable_const.div
      ((Complex.continuous_cosh.measurable.comp
        (Complex.continuous_ofReal.measurable.add_const _)).pow_const 2)
  have hcompact (t : ℝ) (ht : r ≤ |t|) : ‖V t‖ ≤ 2 / r ^ 2 := by
    have hsin : r ≤ |Real.sinh t| :=
      ht.trans (Real.abs_sinh t ▸ Real.self_le_sinh_iff.mpr (abs_nonneg t))
    have hsq := pow_le_pow_left₀ hr.le hsin 2
    rw [sq_abs] at hsq
    have hlo : r ^ 2 ≤ ‖Complex.cosh ((t : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 := by
      rw [sq_norm_cosh_real_add_imag]
      exact hsq.trans (le_add_of_nonneg_right (sq_nonneg _))
    dsimp only [V]
    rw [norm_div, norm_pow, Complex.norm_ofNat]
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hr 2) hlo
  have hout (t : ℝ) (ht : 64 ≤ |t|) : ‖V t‖ ≤ 2 * Real.exp (-|t| / 8) := by
    have hpos : ‖V t‖ ≤ 2 * Real.exp (-2 * (|t| - 1)) := by
      rcases le_or_gt 0 t with ht₀ | ht₀
      · rw [abs_of_nonneg ht₀] at ht ⊢
        exact norm_tail_limiting_potential_le ht
      · rw [abs_of_neg ht₀] at ht ⊢
        have he : -((t : ℂ) + (y : ℂ) * Complex.I) =
            ((-t : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I := by push_cast; ring
        unfold V
        rw [← Complex.cosh_neg ((t : ℂ) + (y : ℂ) * Complex.I), he]
        exact norm_tail_limiting_potential_le ht
    exact hpos.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [ht])) (by norm_num))
  obtain ⟨hi, hb, _⟩ := exponential_tail_integral_bounds hV (by norm_num) hout
  have hb' : (∫ t in {t : ℝ | 64 ≤ |t|}, ‖V t‖) ≤ 32 := by
    norm_num at hb ⊢
    exact hb
  obtain ⟨hVi, hVb⟩ := strip_integral_bounds_of_outer (hr₁.trans (by norm_num)) hV
    (fun t ht _ => hcompact t ht) hi hb'
  exact integrableOn_compl_Icc_and_integral_norm_le hVi hVb

end NLW
