module

public import NLW.Oscillator.StripLog
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Assembly of the rescaled strip limits

The local expansion and the unscaled tail estimates control the two global
errors after translating the poles to the same height.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

/-- The double pole sampled on a horizontal line a distance `h` below it. -/
@[expose] noncomputable def stripPoleKernel (h t : ℝ) : ℂ :=
  (((t : ℂ) - Complex.I * (h : ℂ)) ^ 2)⁻¹

/-- The change of variables `x = u * t` with the double-pole normalization. -/
@[expose] noncomputable def stripRescale (u : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ((u : ℂ) ^ 2)⁻¹ * f (x / u)

/-- The translated horizontal slice at depth `1/u`. The pulse is cut off
at `T s` for nonzero parameters, and the zero profile is taken on the whole line. -/
@[expose] noncomputable def stripTranslatedPotential (W : ℝ → ℂ → ℂ) (K T : ℝ → ℝ)
    (s u t : ℝ) : ℂ :=
  if s = 0 ∨ |t| ≤ T s then W s ((t : ℂ) + Complex.I * ((K s - 1 / u : ℝ) : ℂ)) else 0

/-- The scalar density of the double-pole kernel on a horizontal line. -/
theorem norm_stripPoleKernel (h t : ℝ) : ‖stripPoleKernel h t‖ = (t ^ 2 + h ^ 2)⁻¹ := by
  rw [stripPoleKernel, norm_inv, norm_pow, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, pow_two]

private theorem integrable_cauchy_density :
    Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) := by
  have hcont : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
    (continuous_const.add (continuous_id.pow 2)).inv₀ (fun t : ℝ => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)).ne')
  apply integrable_of_intervalIntegral_norm_tendsto Real.pi
    (fun t : ℝ => hcont.integrableOn_Ioc (a := -t) (b := t))
    (tendsto_neg_atTop_atBot : Tendsto (fun t : ℝ => -t) atTop atBot) tendsto_id
  have hnorm (t : ℝ) : ‖(1 + t ^ 2)⁻¹‖ = (1 + t ^ 2)⁻¹ :=
    Real.norm_of_nonneg (by positivity)
  simp_rw [hnorm, integral_inv_one_add_sq]
  have htop := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop
  have hbot := tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot
  simpa only [id_eq, Function.comp_apply, show Real.pi / 2 - -(Real.pi / 2) = Real.pi by ring] using
    htop.sub (hbot.comp tendsto_neg_atTop_atBot)

private theorem integral_cauchy_density :
    (∫ t : ℝ, (1 + t ^ 2)⁻¹) = Real.pi := by
  rw [integral_of_hasDerivAt_of_tendsto Real.hasDerivAt_arctan' integrable_cauchy_density
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot)
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)]
  ring

private theorem continuous_stripPoleKernel {h : ℝ} (hh : 0 < h) :
    Continuous (stripPoleKernel h) := by
  apply (Complex.continuous_ofReal.sub continuous_const).pow 2 |>.inv₀
  intro t
  apply pow_ne_zero
  intro he
  have hi := congrArg Complex.im he
  simp [Complex.sub_im, Complex.mul_im] at hi
  exact hh.ne' hi

private theorem pole_tail_le_density {h r t : ℝ} (hr : 0 < r) (ht : r < |t|) :
    ‖stripPoleKernel h t‖ ≤ (1 + (r ^ 2)⁻¹) * (1 + t ^ 2)⁻¹ := by
  have ht₂ : r ^ 2 ≤ t ^ 2 := by
    calc
      r ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hr.le ht.le 2
      _ = t ^ 2 := sq_abs t
  have ht₀ : 0 < t ^ 2 := (pow_pos hr 2).trans_le ht₂
  rw [norm_stripPoleKernel]
  calc
    (t ^ 2 + h ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ :=
      inv_anti₀ ht₀ (le_add_of_nonneg_right (sq_nonneg h))
    _ ≤ (1 + (r ^ 2)⁻¹) * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        (t ^ 2)⁻¹ * (1 + t ^ 2) = 1 + (t ^ 2)⁻¹ := by
          rw [mul_add, mul_one, inv_mul_cancel₀ ht₀.ne', add_comm]
        _ ≤ 1 + (r ^ 2)⁻¹ := add_le_add_right (inv_anti₀ (pow_pos hr 2) ht₂) 1

/-- The norm of the unit-offset pole has total integral `π`. -/
theorem integral_norm_stripPoleKernel_one :
    (∫ t : ℝ, ‖stripPoleKernel 1 t‖) = Real.pi := by
  simpa only [norm_stripPoleKernel, one_pow, add_comm] using integral_cauchy_density

/-- The double-pole kernel is integrable on every line positively offset from its pole. -/
theorem integrable_stripPoleKernel {h : ℝ} (hh : 0 < h) :
    Integrable (stripPoleKernel h) := by
  have hc := continuous_stripPoleKernel hh
  have hloc := hc.integrableOn_Icc (μ := volume) (a := (-1 : ℝ)) (b := 1)
  have htail : IntegrableOn (stripPoleKernel h) (Icc (-1 : ℝ) 1)ᶜ := by
    apply (integrable_cauchy_density.const_mul (1 + ((1 : ℝ) ^ 2)⁻¹)).integrableOn.mono'
      hc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc.compl] with t ht
    exact pole_tail_le_density zero_lt_one (lt_of_not_ge (fun h => ht (abs_le.mp h)))
  simpa only [union_compl_self, integrableOn_univ] using hloc.union htail

private theorem integral_norm_mul_pole_tail_le {h r : ℝ} (hh : 0 < h) (hr : 0 < r)
    (c : ℂ) :
    (∫ t in (Icc (-r) r)ᶜ, ‖c * stripPoleKernel h t‖) ≤
      ‖c‖ * (1 + (r ^ 2)⁻¹) * Real.pi := by
  let b := ‖c‖ * (1 + (r ^ 2)⁻¹)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbi := integrable_cauchy_density.const_mul b
  calc
    _ ≤ ∫ t in (Icc (-r) r)ᶜ, b * (1 + t ^ 2)⁻¹ := by
      apply integral_mono_ae ((integrable_stripPoleKernel hh).const_mul c).norm.integrableOn
        hbi.integrableOn
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc.compl] with t ht
      change ‖c * stripPoleKernel h t‖ ≤ (‖c‖ * (1 + (r ^ 2)⁻¹)) * (1 + t ^ 2)⁻¹
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (pole_tail_le_density hr (lt_of_not_ge (fun h => ht (abs_le.mp h)))) (norm_nonneg _)
    _ ≤ ∫ t : ℝ, b * (1 + t ^ 2)⁻¹ :=
      setIntegral_le_integral hbi (ae_of_all _ fun _ => mul_nonneg hb (by positivity))
    _ = _ := by rw [integral_const_mul, integral_cauchy_density]

private theorem stripRescale_pole {u : ℝ} (hu : 0 < u) (c : ℂ) (x : ℝ) :
    stripRescale u (fun t => c * stripPoleKernel (1 / u) t) x = c * stripPoleKernel 1 x := by
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  have hx : (x : ℂ) - Complex.I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [Complex.sub_im] at hi
  simp only [stripRescale, stripPoleKernel, Complex.ofReal_div, Complex.ofReal_one, mul_one]
  rw [show (x : ℂ) / (u : ℂ) - Complex.I * (1 / (u : ℂ)) =
      ((x : ℂ) - Complex.I) / (u : ℂ) by ring]
  field_simp

private theorem stripRescale_sub (u : ℝ) (f g : ℝ → ℂ) (x : ℝ) :
    stripRescale u f x - stripRescale u g x = stripRescale u (fun t => f t - g t) x := by
  simp only [stripRescale, mul_sub]

private theorem integral_norm_stripRescale {u : ℝ} (hu : 0 < u) (f : ℝ → ℂ) :
    (∫ x : ℝ, ‖stripRescale u f x‖) = (∫ t : ℝ, ‖f t‖) / u := by
  simp only [stripRescale, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hu]
  rw [integral_const_mul, Measure.integral_comp_div (fun t => ‖f t‖), abs_of_pos hu,
    smul_eq_mul]
  field_simp

/-- A local logarithmic residual and an unscaled tail bound give a global
rescaled error of order `1/u` for a prescribed double-pole coefficient. -/
theorem integrable_stripRescale_sub_pole_and_integral_norm_le
    {u r A B : ℝ} (hu : 0 < u) (hur : 1 / u ≤ r) (hr : r ≤ 1) (hA : 0 ≤ A)
    (f : ℝ → ℂ) (c : ℂ) (hf : AEStronglyMeasurable f volume)
    (hlocal : ∀ t, |t| ≤ r →
      ‖f t - c * stripPoleKernel (1 / u) t‖ ≤
        A * (1 + |Real.log ‖(t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)‖|))
    (htail : IntegrableOn f (Icc (-r) r)ᶜ)
    (htail_bound : (∫ t in (Icc (-r) r)ᶜ, ‖f t‖) ≤ B) :
    Integrable (fun x => stripRescale u f x - c * stripPoleKernel 1 x) ∧
    (∫ x : ℝ, ‖stripRescale u f x - c * stripPoleKernel 1 x‖) ≤
      (6 * A + B + ‖c‖ * (1 + (r ^ 2)⁻¹) * Real.pi) / u := by
  have hh : 0 < 1 / u := one_div_pos.mpr hu
  have hr₀ : 0 < r := hh.trans_le hur
  let g := fun t => f t - c * stripPoleKernel (1 / u) t
  let L := fun t : ℝ => 1 + |Real.log ‖(t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)‖|
  have hLm : Continuous L := continuous_one_add_abs_log_norm_sub_imaginary hh
  have hL : IntegrableOn (fun t => A * L t) (Icc (-r) r) :=
    (hLm.integrableOn_Icc (μ := volume)).const_mul A
  have hg_loc : IntegrableOn g (Icc (-r) r) := by
    have hgm : AEStronglyMeasurable g volume :=
      hf.sub ((continuous_stripPoleKernel hh).const_mul c).aestronglyMeasurable
    apply hL.mono' (hgm.mono_measure Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    exact hlocal t (abs_le.mpr ht)
  have hp := (integrable_stripPoleKernel hh).const_mul c
  have hg_tail : IntegrableOn g (Icc (-r) r)ᶜ := htail.sub hp.integrableOn
  have hg : Integrable g := by
    simpa only [union_compl_self, integrableOn_univ] using hg_loc.union hg_tail
  have hg_loc_bound : (∫ t in Icc (-r) r, ‖g t‖) ≤ 6 * A := by
    calc
      _ ≤ ∫ t in Icc (-r) r, A * L t := by
        apply integral_mono_ae hg_loc.norm hL
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
        exact hlocal t (abs_le.mpr ht)
      _ = A * (∫ t in -r..r, L t) := by
        rw [integral_const_mul, integral_Icc_eq_integral_Ioc,
          intervalIntegral.integral_of_le (neg_le_self hr₀.le)]
      _ ≤ 6 * A := by
        rw [mul_comm 6 A]
        exact mul_le_mul_of_nonneg_left
          (integral_one_add_abs_log_norm_sub_imaginary_le hh (hur.trans hr) hr₀.le hr) hA
  have hg_tail_bound : (∫ t in (Icc (-r) r)ᶜ, ‖g t‖) ≤
      B + ‖c‖ * (1 + (r ^ 2)⁻¹) * Real.pi := by
    calc
      _ ≤ ∫ t in (Icc (-r) r)ᶜ, (‖f t‖ + ‖c * stripPoleKernel (1 / u) t‖) :=
        integral_mono hg_tail.norm (htail.norm.add hp.norm.integrableOn)
          (fun _ => norm_sub_le _ _)
      _ ≤ _ := by
        rw [integral_add htail.norm hp.norm.integrableOn]
        exact add_le_add htail_bound (integral_norm_mul_pole_tail_le hh hr₀ c)
  have he (x : ℝ) : stripRescale u f x - c * stripPoleKernel 1 x = stripRescale u g x := by
    rw [← stripRescale_pole hu c x, stripRescale_sub]
  simp_rw [he]
  refine ⟨(hg.comp_div hu.ne').const_mul _, ?_⟩
  rw [integral_norm_stripRescale hu, ← integral_add_compl (s := Icc (-r) r) measurableSet_Icc hg.norm]
  refine div_le_div_of_nonneg_right ?_ hu.le
  calc
    _ ≤ 6 * A + (B + ‖c‖ * (1 + (r ^ 2)⁻¹) * Real.pi) :=
      add_le_add hg_loc_bound hg_tail_bound
    _ = _ := (add_assoc _ _ _).symm

/-- The quantitative (L^1) assembly for the translated strip limits. The
unscaled tail hypotheses are on the zero profile and on the difference
quotient of the cut-off translated slices. For every `u` with `1/u ≤ r`,
the zero-profile error is bounded by `C/u` and the difference-quotient error
by `C * (1/u + s)`. -/
theorem strip_rescaling_l1_estimates
    (W : ℝ → ℂ → ℂ) (K T : ℝ → ℝ) (E : ℝ → ℂ → ℂ)
    {r s₀ A B : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ 1 / 4)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcut : ∀ s, 0 < s → s ≤ s₀ → r ≤ T s)
    (hmeas : ∀ u, 0 < u → 1 / u ≤ r → ∀ s, 0 ≤ s → s ≤ s₀ →
      AEStronglyMeasurable (stripTranslatedPotential W K T s u) volume)
    (hexp : ∀ u, 0 < u → 1 / u ≤ r → ∀ s, 0 ≤ s → s ≤ s₀ → ∀ t, |t| ≤ r →
      let z := (t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)
      W s (Complex.I * (K s : ℂ) + z) = -(stripPoleCoefficient s : ℂ) / z ^ 2 + E s z)
    (hE₀ : ∀ u, 0 < u → 1 / u ≤ r → ∀ t, |t| ≤ r →
      let z := (t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)
      ‖E 0 z‖ ≤ A * (1 + |Real.log ‖z‖|))
    (hE : ∀ u, 0 < u → 1 / u ≤ r → ∀ s, 0 < s → s ≤ s₀ → ∀ t, |t| ≤ r →
      let z := (t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)
      ‖E s z - E 0 z‖ ≤ A * s * (1 + |Real.log ‖z‖|))
    (htail₀ : ∀ u, 0 < u → 1 / u ≤ r →
      IntegrableOn (stripTranslatedPotential W K T 0 u) (Icc (-r) r)ᶜ ∧
      (∫ t in (Icc (-r) r)ᶜ, ‖stripTranslatedPotential W K T 0 u t‖) ≤ B)
    (htail : ∀ u, 0 < u → 1 / u ≤ r → ∀ s, 0 < s → s ≤ s₀ →
      let q := fun t =>
        (stripTranslatedPotential W K T s u t - stripTranslatedPotential W K T 0 u t) / (s : ℂ)
      IntegrableOn q (Icc (-r) r)ᶜ ∧ (∫ t in (Icc (-r) r)ᶜ, ‖q t‖) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, 0 < u → 1 / u ≤ r →
      let U := fun s => stripRescale u (stripTranslatedPotential W K T s u)
      (Integrable (fun x => U 0 x - (-2 : ℂ) * stripPoleKernel 1 x) ∧
        (∫ x : ℝ, ‖U 0 x - (-2 : ℂ) * stripPoleKernel 1 x‖) ≤ C / u) ∧
      ∀ s, 0 < s → s ≤ s₀ →
        Integrable (fun x => (U s x - U 0 x) / (s : ℂ) - (-6 : ℂ) * stripPoleKernel 1 x) ∧
        (∫ x : ℝ, ‖(U s x - U 0 x) / (s : ℂ) - (-6 : ℂ) * stripPoleKernel 1 x‖) ≤
          C * (1 / u + s) := by
  let D := (1 + (r ^ 2)⁻¹) * Real.pi
  have hD : 0 ≤ D :=
    mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (pow_pos hr 2).le)) Real.pi_pos.le
  let C := 1 + (6 * A + B + 22 * D) + 64 * Real.pi
  have hC₀ : 6 * A + B + 22 * D ≤ C := by dsimp [C]; linarith only [Real.pi_pos]
  have hC₁ : 64 * Real.pi ≤ C := by dsimp [C]; linarith only [hA, hB, hD]
  have hC : 0 < C := lt_of_lt_of_le (mul_pos (by norm_num) Real.pi_pos) hC₁
  refine ⟨C, hC, ?_⟩
  intro u hu hur
  let F := fun s => stripTranslatedPotential W K T s u
  let z := fun t : ℝ => (t : ℂ) - Complex.I * ((1 / u : ℝ) : ℂ)
  have hF (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ s₀) (t : ℝ) (ht : |t| ≤ r) :
      F s t = -(stripPoleCoefficient s : ℂ) * stripPoleKernel (1 / u) t + E s (z t) := by
    have hmem : s = 0 ∨ |t| ≤ T s := by
      rcases hs.eq_or_lt with he | hp
      · exact Or.inl he.symm
      · exact Or.inr (ht.trans (hcut s hp hs'))
    have harg : (t : ℂ) + Complex.I * ((K s - 1 / u : ℝ) : ℂ) =
        Complex.I * (K s : ℂ) + z t := by
      dsimp [z]
      push_cast
      ring
    change stripTranslatedPotential W K T s u t = _
    rw [stripTranslatedPotential, ite_eq_left hmem, harg]
    simpa only [z, stripPoleKernel, div_eq_mul_inv] using hexp u hu hur s hs hs' t ht
  have hloc₀ (t : ℝ) (ht : |t| ≤ r) :
      ‖F 0 t - (-2 : ℂ) * stripPoleKernel (1 / u) t‖ ≤ A * (1 + |Real.log ‖z t‖|) := by
    rw [hF 0 le_rfl hs₀.le t ht, stripPoleCoefficient_zero, Complex.ofReal_ofNat, add_sub_cancel_left]
    exact hE₀ u hu hur t ht
  obtain ⟨hi₀, hb₀⟩ := integrable_stripRescale_sub_pole_and_integral_norm_le hu hur hr₁ hA
    (F 0) (-2) (hmeas u hu hur 0 le_rfl hs₀.le) hloc₀ (htail₀ u hu hur).1 (htail₀ u hu hur).2
  refine ⟨⟨hi₀, hb₀.trans ?_⟩, ?_⟩
  · apply div_le_div_of_nonneg_right _ hu.le
    rw [norm_neg, Complex.norm_ofNat]
    calc
      _ = 6 * A + B + 2 * D := by dsimp [D]; ring
      _ ≤ 6 * A + B + 22 * D := by linarith only [hD]
      _ ≤ C := hC₀
  intro s hs hs'
  let q := fun t => (F s t - F 0 t) / (s : ℂ)
  let d := (stripPoleCoefficient s - 2) / s
  have hd₆ : |d - 6| ≤ 64 * s :=
    abs_stripPoleCoefficient_sub_two_div_sub_six_le hs (hs'.trans hs₁)
  have hd : |d| ≤ 22 := by
    have hds := abs_le.mp hd₆
    exact abs_le.mpr ⟨by linarith only [hds.1, hs'.trans hs₁],
      by linarith only [hds.2, hs'.trans hs₁]⟩
  have hsm := (hmeas u hu hur s hs.le hs').sub (hmeas u hu hur 0 le_rfl hs₀.le)
  have hqm : AEStronglyMeasurable q volume := by
    simpa only [q, F, div_eq_mul_inv, Pi.sub_apply] using hsm.mul_const (s : ℂ)⁻¹
  have hloc (t : ℝ) (ht : |t| ≤ r) :
      ‖q t - (-(d : ℂ)) * stripPoleKernel (1 / u) t‖ ≤ A * (1 + |Real.log ‖z t‖|) := by
    have he : q t - (-(d : ℂ)) * stripPoleKernel (1 / u) t =
        (E s (z t) - E 0 (z t)) / (s : ℂ) := by
      dsimp only [q, d]
      rw [hF s hs.le hs' t ht, hF 0 le_rfl hs₀.le t ht, stripPoleCoefficient_zero]
      push_cast
      simp only [div_eq_mul_inv]
      ring
    rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_iff₀ hs]
    calc
      _ ≤ A * s * (1 + |Real.log ‖z t‖|) := hE u hu hur s hs hs' t ht
      _ = _ := by ring
  obtain ⟨hiq, hbq⟩ := integrable_stripRescale_sub_pole_and_integral_norm_le hu hur hr₁ hA
    q (-(d : ℂ)) hqm hloc (htail u hu hur s hs hs').1 (htail u hu hur s hs hs').2
  have hbq' : (∫ x : ℝ, ‖stripRescale u q x - (-(d : ℂ)) * stripPoleKernel 1 x‖) ≤ C / u := by
    apply hbq.trans (div_le_div_of_nonneg_right _ hu.le)
    calc
      _ = 6 * A + B + |d| * D := by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; dsimp [D]; ring
      _ ≤ 6 * A + B + 22 * D := add_le_add_right (mul_le_mul_of_nonneg_right hd hD) _
      _ ≤ C := hC₀
  let P := fun x => -((d - 6 : ℝ) : ℂ) * stripPoleKernel 1 x
  have hiP : Integrable P := (integrable_stripPoleKernel zero_lt_one).const_mul _
  have hbP : (∫ x : ℝ, ‖P x‖) ≤ C * s := by
    simp only [P, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [integral_const_mul, integral_norm_stripPoleKernel_one]
    calc
      _ ≤ (64 * s) * Real.pi := mul_le_mul_of_nonneg_right hd₆ Real.pi_pos.le
      _ = (64 * Real.pi) * s := by ring
      _ ≤ C * s := mul_le_mul_of_nonneg_right hC₁ hs.le
  have hsplit (x : ℝ) :
      (stripRescale u (F s) x - stripRescale u (F 0) x) / (s : ℂ) -
        (-6 : ℂ) * stripPoleKernel 1 x =
      (stripRescale u q x - (-(d : ℂ)) * stripPoleKernel 1 x) + P x := by
    simp only [stripRescale, q, P, Complex.ofReal_sub, Complex.ofReal_ofNat, div_eq_mul_inv]
    ring
  change Integrable (fun x => (stripRescale u (F s) x - stripRescale u (F 0) x) / (s : ℂ) -
    (-6 : ℂ) * stripPoleKernel 1 x) ∧
    (∫ x : ℝ, ‖(stripRescale u (F s) x - stripRescale u (F 0) x) / (s : ℂ) -
      (-6 : ℂ) * stripPoleKernel 1 x‖) ≤ C * (1 / u + s)
  simp_rw [hsplit]
  refine ⟨hiq.add hiP, ?_⟩
  calc
    _ ≤ ∫ x : ℝ, (‖stripRescale u q x - (-(d : ℂ)) * stripPoleKernel 1 x‖ + ‖P x‖) :=
      integral_mono (hiq.add hiP).norm (hiq.norm.add hiP.norm) (fun _ => norm_add_le _ _)
    _ ≤ C / u + C * s := by rw [integral_add hiq.norm hiP.norm]; exact add_le_add hbq' hbP
    _ = _ := by ring

end NLW
