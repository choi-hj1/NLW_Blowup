module

public import NLW.Scalar.NarrowPairing
public import Mathlib.MeasureTheory.Function.L2Space

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Spacetime localization and transition estimates for the narrow test

A sharp Gårding estimate and the two operator composition bounds transfer
the integrated principal pairing to squared spacetime norms. The errors are
integrated against the squared field norm on each time slice.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "⟪" u ", " v "⟫" => inner ℂ u v
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)
local notation "Op" => E →L[ℂ] E

private theorem narrow_rpow_le {H h p q : ℝ} (hH : 0 < H) (hHh : H ≤ h)
    (hh : h ≤ 1) (hq : 0 ≤ q) (hqp : q ≤ p) : H ^ p ≤ h ^ q :=
  (Real.rpow_le_rpow_of_exponent_ge hH (hHh.trans hh) hqp).trans
    (Real.rpow_le_rpow hH.le hHh hq)

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem integral_narrow_field_sq_le {a b M : ℝ} {Y : ℝ → E}
    (hY : MemLp Y 2 (μ[a,b])) (hM : lpNorm Y 2 (μ[a,b]) ≤ M) :
    (∫ t, ‖Y t‖ ^ 2 ∂μ[a,b]) ≤ M ^ 2 := by
  have heq : lpNorm Y 2 (μ[a,b]) ^ 2 = ∫ t, ‖Y t‖ ^ 2 ∂μ[a,b] := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      hY.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [← heq]
  exact (sq_le_sq₀ lpNorm_nonneg (lpNorm_nonneg.trans hM)).2 hM

omit [CompleteSpace E] in
/-- The complex norm bound from the integrated narrow pairing controls
the real part in the same order of the two inner product slots. -/
theorem integral_re_inner_le_norm_integral_inner {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → E} (hf : MemLp f 2 (μ[a,b])) (hg : MemLp g 2 (μ[a,b])) :
    (∫ t in a..b, (⟪f t, g t⟫).re) ≤ ‖∫ t in a..b, ⟪f t, g t⟫‖ := by
  refine (le_abs_self _).trans ?_
  simpa only [real_inner_eq_re_inner ℂ, inner_re_symm (g _) (f _), RCLike.re_eq_complex_re] using
    abs_integral_real_inner_le_norm_integral_inner hab hf hg

/-- An integrated upper bound for the principal pairing controls narrow
localization. Here `S` is the quantization of the square of the localization
symbol and `Q` is its self-adjoint quantization before squaring. The Gårding
bound applies to `L - c • S`. Both errors are absorbed using the time-`L²`
bound for `Y`, and the estimate is independent of the length of `[a,b]`. -/
theorem narrow_integrated_localization {a b h c A Cg Cs M : ℝ}
    (hab : a ≤ b) (hh₀ : 0 ≤ h) (hh : h ≤ 1) (hc : 0 < c)
    (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs)
    {H : ℝ → ℝ} {Y : ℝ → E} {L S Q : ℝ → Op}
    (hH : ∀ t ∈ Ioc a b, 0 < H t ∧ H t ≤ h)
    (hY : MemLp Y 2 (μ[a,b])) (hM : lpNorm Y 2 (μ[a,b]) ≤ M)
    (hLY : MemLp (fun t ↦ L t (Y t)) 2 (μ[a,b]))
    (hQmeas : AEStronglyMeasurable (fun t ↦ Q t (Y t)) (μ[a,b]))
    (hQ : ∀ t ∈ Ioc a b, (Q t).adjoint = Q t)
    (hpair : (∫ t in a..b, (⟪Y t, L t (Y t)⟫).re) ≤ A * h ^ (1 / 2 : ℝ))
    (hgard : ∀ t ∈ Ioc a b, -(Cg * H t ^ (1 - 1 / 100 : ℝ) * ‖Y t‖ ^ 2) ≤
      (⟪Y t, (L t - c • S t) (Y t)⟫).re)
    (hcomp : ∀ t ∈ Ioc a b, ‖S t - (Q t).comp (Q t)‖ ≤ Cs * H t ^ (1 - 2 / 100 : ℝ)) :
    MemLp (fun t ↦ Q t (Y t)) 2 (μ[a,b]) ∧
      (∫ t in a..b, ‖Q t (Y t)‖ ^ 2) ≤
        ((A + (Cg + c * Cs) * M ^ 2) / c) * h ^ (1 / 2 : ℝ) := by
  let p := fun t ↦ (⟪Y t, L t (Y t)⟫).re
  let D := (Cg + c * Cs) * h ^ (1 / 2 : ℝ)
  have hD : 0 ≤ D := mul_nonneg (add_nonneg hCg (mul_nonneg hc.le hCs))
    (Real.rpow_nonneg hh₀ _)
  have hp : Integrable p (μ[a,b]) := by
    have hinner : Integrable (fun t ↦ ⟪Y t, L t (Y t)⟫) (μ[a,b]) :=
      (hY.norm.integrable_mul hLY.norm).mono'
        (continuous_inner.comp_aestronglyMeasurable
          (hY.aestronglyMeasurable.prodMk hLY.aestronglyMeasurable))
        (Eventually.of_forall fun t ↦ norm_inner_le_norm (Y t) (L t (Y t)))
    exact hinner.re
  have hcompare : ∀ᵐ t ∂μ[a,b], c * ‖Q t (Y t)‖ ^ 2 ≤ p t + D * ‖Y t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨htpos, htmax⟩ := hH t ht
    have hrateG := narrow_rpow_le htpos htmax hh (q := 1 / 2) (p := 1 - 1 / 100)
      (by norm_num) (by norm_num)
    have hrateS := narrow_rpow_le htpos htmax hh (q := 1 / 2) (p := 1 - 2 / 100)
      (by norm_num) (by norm_num)
    have hGardError := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrateG hCg)
      (sq_nonneg ‖Y t‖)
    have hg := hgard t ht
    simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right_eq_smul,
      Complex.sub_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hg
    let F := S t - (Q t).comp (Q t)
    have hself : ⟪Y t, Q t (Q t (Y t))⟫ = ⟪Q t (Y t), Q t (Y t)⟫ := by
      simpa only [hQ t ht] using
        ContinuousLinearMap.adjoint_inner_right (Q t) (Y t) (Q t (Y t))
    have herr : -(⟪Y t, F (Y t)⟫).re ≤ Cs * h ^ (1 / 2 : ℝ) * ‖Y t‖ ^ 2 := by
      calc
        _ ≤ ‖⟪Y t, F (Y t)⟫‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
        _ ≤ ‖Y t‖ * ‖F (Y t)‖ := norm_inner_le_norm _ _
        _ ≤ ‖Y t‖ * (‖F‖ * ‖Y t‖) :=
          mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _)
        _ = ‖F‖ * ‖Y t‖ ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((hcomp t ht).trans (mul_le_mul_of_nonneg_left hrateS hCs)) (sq_nonneg _)
    have herr_eq : (⟪Y t, F (Y t)⟫).re = (⟪Y t, S t (Y t)⟫).re - ‖Q t (Y t)‖ ^ 2 := by
      simp only [F, sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right, hself,
        ← RCLike.re_eq_complex_re, map_sub, inner_self_eq_norm_sq]
    rw [herr_eq] at herr
    have hscaled := mul_le_mul_of_nonneg_left herr hc.le
    dsimp only [p, D]
    linarith only [hg, hscaled, hGardError]
  have hYsq := hY.norm.integrable_sq
  have hmajor := hp.add (hYsq.const_mul D)
  have hQbound : ∀ᵐ t ∂μ[a,b], ‖Q t (Y t)‖ ^ 2 ≤ c⁻¹ * (p t + D * ‖Y t‖ ^ 2) :=
    hcompare.mono fun t ht ↦ by
      rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
      exact ht
  have hQsq : Integrable (fun t ↦ ‖Q t (Y t)‖ ^ 2) (μ[a,b]) :=
    (hmajor.const_mul c⁻¹).mono_nonneg (hQmeas.norm.pow 2)
      (Eventually.of_forall fun t ↦ sq_nonneg _) hQbound
  refine ⟨(memLp_two_iff_integrable_sq_norm hQmeas).2 hQsq, ?_⟩
  rw [intervalIntegral.integral_of_le hab] at hpair ⊢
  have hint := integral_mono_ae (hQsq.const_mul c) hmajor hcompare
  simp only [Pi.add_apply] at hint
  rw [integral_const_mul, integral_add hp (hYsq.const_mul D), integral_const_mul] at hint
  have hfield := mul_le_mul_of_nonneg_left (integral_narrow_field_sq_le hY hM) hD
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c]
  change (∫ t, p t ∂μ[a,b]) ≤ _ at hpair
  dsimp only [D] at hint hfield
  linarith only [hint, hpair, hfield]

/-- The narrow localization estimate also controls a transition operator
`T` whose composition error relative to `R ∘ Q` has order
`H ^ (1 - 2 / 100 : ℝ)`. Each localized field is square integrable in
time, and both squared spacetime norms are bounded at rate `h ^ (1 / 2 : ℝ)`. -/
theorem narrow_integrated_localization_and_transition {a b h c A Cg Cs Ct B M : ℝ}
    (hab : a ≤ b) (hh₀ : 0 ≤ h) (hh : h ≤ 1) (hc : 0 < c)
    (hCg : 0 ≤ Cg) (hCs : 0 ≤ Cs) (hCt : 0 ≤ Ct)
    {H : ℝ → ℝ} {Y : ℝ → E} {L S Q R T : ℝ → Op}
    (hH : ∀ t ∈ Ioc a b, 0 < H t ∧ H t ≤ h)
    (hY : MemLp Y 2 (μ[a,b])) (hM : lpNorm Y 2 (μ[a,b]) ≤ M)
    (hLY : MemLp (fun t ↦ L t (Y t)) 2 (μ[a,b]))
    (hQmeas : AEStronglyMeasurable (fun t ↦ Q t (Y t)) (μ[a,b]))
    (hTmeas : AEStronglyMeasurable (fun t ↦ T t (Y t)) (μ[a,b]))
    (hQ : ∀ t ∈ Ioc a b, (Q t).adjoint = Q t)
    (hpair : (∫ t in a..b, (⟪Y t, L t (Y t)⟫).re) ≤ A * h ^ (1 / 2 : ℝ))
    (hgard : ∀ t ∈ Ioc a b, -(Cg * H t ^ (1 - 1 / 100 : ℝ) * ‖Y t‖ ^ 2) ≤
      (⟪Y t, (L t - c • S t) (Y t)⟫).re)
    (hcomp : ∀ t ∈ Ioc a b, ‖S t - (Q t).comp (Q t)‖ ≤ Cs * H t ^ (1 - 2 / 100 : ℝ))
    (hR : ∀ t ∈ Ioc a b, ‖R t‖ ≤ B)
    (hT : ∀ t ∈ Ioc a b, ‖T t - (R t).comp (Q t)‖ ≤ Ct * H t ^ (1 - 2 / 100 : ℝ)) :
    let K := (A + (Cg + c * Cs) * M ^ 2) / c
    (MemLp (fun t ↦ Q t (Y t)) 2 (μ[a,b]) ∧
      (∫ t in a..b, ‖Q t (Y t)‖ ^ 2) ≤ K * h ^ (1 / 2 : ℝ)) ∧
    (MemLp (fun t ↦ T t (Y t)) 2 (μ[a,b]) ∧
      (∫ t in a..b, ‖T t (Y t)‖ ^ 2) ≤
        (2 * B ^ 2 * K + 2 * Ct ^ 2 * M ^ 2) * h ^ (1 / 2 : ℝ)) := by
  intro K
  obtain ⟨hQ₂, hQint⟩ :=
    narrow_integrated_localization hab hh₀ hh hc hCg hCs hH hY hM hLY hQmeas hQ hpair hgard hcomp
  refine ⟨⟨hQ₂, hQint⟩, ?_⟩
  let D := 2 * Ct ^ 2 * h ^ (1 / 2 : ℝ)
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (Real.rpow_nonneg hh₀ _)
  have hcompare : ∀ᵐ t ∂μ[a,b], ‖T t (Y t)‖ ^ 2 ≤
      (2 * B ^ 2) * ‖Q t (Y t)‖ ^ 2 + D * ‖Y t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    let F := T t - (R t).comp (Q t)
    have hsplit : T t (Y t) = F (Y t) + R t (Q t (Y t)) := by
      simp only [F, sub_apply, ContinuousLinearMap.comp_apply, sub_add_cancel]
    have hr := (R t).le_opNorm (Q t (Y t)) |>.trans
      (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _))
    obtain ⟨htpos, htmax⟩ := hH t ht
    have hrate := narrow_rpow_le htpos htmax hh (q := 1 / 4) (p := 1 - 2 / 100)
      (by norm_num) (by norm_num)
    have hf := (F.le_opNorm (Y t)).trans (mul_le_mul_of_nonneg_right
      ((hT t ht).trans (mul_le_mul_of_nonneg_left hrate hCt)) (norm_nonneg _))
    have hnorm : ‖T t (Y t)‖ ≤ Ct * h ^ (1 / 4 : ℝ) * ‖Y t‖ + B * ‖Q t (Y t)‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hf hr)
    have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hnorm)).2 hnorm
    have hquarter : (h ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = h ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hh₀]
      norm_num
    calc
      _ ≤ _ := hsq
      _ ≤ 2 * (B * ‖Q t (Y t)‖) ^ 2 + 2 * (Ct * h ^ (1 / 4 : ℝ) * ‖Y t‖) ^ 2 := by
        nlinarith only [sq_nonneg (Ct * h ^ (1 / 4 : ℝ) * ‖Y t‖ - B * ‖Q t (Y t)‖)]
      _ = _ := by simp only [D, mul_pow, hquarter]; ring
  have hQsq := hQ₂.norm.integrable_sq
  have hYsq := hY.norm.integrable_sq
  have hmajor := (hQsq.const_mul (2 * B ^ 2)).add (hYsq.const_mul D)
  have hTsq := hmajor.mono_nonneg (hTmeas.norm.pow 2)
    (Eventually.of_forall fun t ↦ sq_nonneg _) hcompare
  refine ⟨(memLp_two_iff_integrable_sq_norm hTmeas).2 hTsq, ?_⟩
  rw [intervalIntegral.integral_of_le hab] at hQint ⊢
  have hint := integral_mono_ae hTsq hmajor hcompare
  simp only [Pi.add_apply, Pi.pow_apply] at hint
  rw [integral_add (hQsq.const_mul _) (hYsq.const_mul _), integral_const_mul, integral_const_mul]
    at hint
  have hfield := mul_le_mul_of_nonneg_left (integral_narrow_field_sq_le hY hM) hD
  have hloc := mul_le_mul_of_nonneg_left hQint (mul_nonneg zero_le_two (sq_nonneg B))
  change (2 * B ^ 2) * (∫ t, ‖Q t (Y t)‖ ^ 2 ∂μ[a,b]) ≤
    (2 * B ^ 2) * (K * h ^ (1 / 2 : ℝ)) at hloc
  dsimp only [D] at hint hfield
  linarith only [hint, hfield, hloc]

end NLW
