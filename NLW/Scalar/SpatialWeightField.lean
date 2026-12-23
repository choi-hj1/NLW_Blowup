module

public import NLW.Scalar.ThresholdSchedule
public import NLW.Scalar.FieldIntegrability

import NLW.Scalar.FieldControl
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial and mixed field norms

The joint regular inverse estimate and the weighted time primitive give the
spatial Fourier slices and the time norms used in the nonproduct estimate.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal NNReal

private theorem field_sobolev_constant_nonneg : 0 ≤ fourierSobolevConstant := by
  let v : Lp ℂ 2 (volume : Measure Space) :=
    indicatorConstLp (s := Metric.ball (0 : Space) 1) 2
      Metric.isOpen_ball.measurableSet measure_ball_lt_top.ne (1 : ℂ)
  have hv : 0 < ‖v‖ := by
    dsimp only [v]
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    exact mul_pos (norm_pos_iff.mpr one_ne_zero)
      (Real.rpow_pos_of_pos (ENNReal.toReal_pos
        (Metric.measure_ball_pos volume (0 : Space) zero_lt_one).ne' measure_ball_lt_top.ne) _)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (norm_fourierUnweight_le v)) hv

private theorem ae_norm_eq_lpNorm_slice
    {μ : Measure ℝ} {u : ℝ → Space → ℂ} {F : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hF : ∀ᵐ a ∂μ, F a =ᵐ[volume] u a) :
    (fun a => ‖F a‖) =ᵐ[μ] fun a => lpNorm (u a) 2 volume :=
  hF.mono fun a ha => (Lp.norm_def (F a)).trans
    (congrArg ENNReal.toReal (eLpNorm_congr_ae ha))

private theorem exists_closed_field_primitive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : ℝ → E} {t : ℝ}
    (hG : MemLp G 2 (volume.restrict (Ioi t)))
    (hprimitive : ∀ s a, t < s → s ≤ a → F a - F s = ∫ r in s..a, G r) :
    ∃ P : ℝ → E, (∀ a ∈ Ioi t, P a = F a) ∧
      (∀ s a, t ≤ s → s ≤ a → P a - P s = ∫ r in s..a, G r) ∧
      AEStronglyMeasurable P (volume.restrict (Ioi t)) := by
  have hInt (s a : ℝ) (hs : t ≤ s) (ha : t ≤ a) : IntervalIntegrable G volume s a := by
    rw [intervalIntegrable_iff, uIoc]
    have hsub : Ioc (min s a) (max s a) ⊆ Ioi t := fun _ hx => (le_min hs ha).trans_lt hx.1
    exact (hG.mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)
  let P := fun a => F (t + 1) + ∫ r in (t + 1)..a, G r
  have ht₁ : t < t + 1 := lt_add_of_pos_right _ zero_lt_one
  have heq (a : ℝ) (ha : a ∈ Ioi t) : P a = F a := by
    rcases le_total (t + 1) a with h | h
    · dsimp only [P]
      rw [← hprimitive _ _ ht₁ h]
      abel
    · dsimp only [P]
      rw [intervalIntegral.integral_symm a (t + 1), ← hprimitive _ _ ha h]
      abel
  have hP (s a : ℝ) (hs : t ≤ s) (ha : s ≤ a) :
      P a - P s = ∫ r in s..a, G r := by
    dsimp only [P]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt _ _ ht₁.le hs)
      (hInt _ _ hs (hs.trans ha))]
    abel
  refine ⟨P, heq, hP, ?_⟩
  have hGc : MemLp G 2 (volume.restrict (Ici t)) := by
    rw [← restrict_Ioi_eq_restrict_Ici]
    exact hG
  have hc := continuousOn_Ici_of_intervalIntegral hGc hP
  have hm := (hc.comp_continuous (continuous_const.max continuous_id)
    (fun a => le_max_left t a)).stronglyMeasurable
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with a ha
  exact congrArg P (max_eq_right ha.le)

private theorem field_fourierL1_timeSobolev_ae {h δ t : ℝ} (hh : 0 < h)
    {q : ℝ → Space → ℂ} {F G : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hF : MemLp F 2 (volume.restrict (Ioi t))) (hG : MemLp G 2 (volume.restrict (Ioi t)))
    (hprimitive : ∀ s a, t ≤ s → s ≤ a → F a - F s = ∫ r in s..a, G r)
    (hq : ∀ᵐ a ∂(volume.restrict (Ioi t)),
      F a =ᵐ[volume] fun x => (fieldTimeWeight h δ a * fourierSobolevWeight x) • q a x) :
    ∀ᵐ a ∂(volume.restrict (Ioi t)),
      Integrable (q a) ∧ fieldTimeWeight h δ a * lpNorm (q a) 1 volume ≤
        fourierSobolevConstant * (lpNorm F 2 (volume.restrict (Ioi t)) +
          lpNorm G 2 (volume.restrict (Ioi t))) := by
  have hpos (a : ℝ) (x : Space) : 0 < fieldTimeWeight h δ a * fourierSobolevWeight x :=
    mul_pos (mul_pos (Real.exp_pos _) (pow_pos (mul_pos hh (Real.exp_pos _)) _))
      (fourierSobolevWeight_pos x)
  let q₀ := fun a x => (fieldTimeWeight h δ a * fourierSobolevWeight x)⁻¹ • F a x
  have hq₀ (a : ℝ) (_ : a ∈ Ioi t) :
      F a =ᵐ[volume] fun x => (fieldTimeWeight h δ a * fourierSobolevWeight x) • q₀ a x :=
    Eventually.of_forall fun x => by
      simp only [q₀, ← mul_smul, mul_inv_cancel₀ (hpos a x).ne', one_smul]
  obtain ⟨_, _, hb⟩ := field_fourierL1_timeSobolev hh hF hG hprimitive hq₀
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hq] with a ha hqa
  have heq : q₀ a =ᵐ[volume] q a := by
    filter_upwards [hqa] with x hx
    simp only [q₀, hx, ← mul_smul, inv_mul_cancel₀ (hpos a x).ne', one_smul]
  refine ⟨(hb a ha).1.congr heq, ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae heq, toReal_eLpNorm]
  exact (hb a ha).2

/-- The regular inverse bounds imply the field estimates of Section 9.4 for the actual jointly
measurable Fourier profile. The primitive identity holds on the open half-line. Its values and
derivative represent the scaled order-three profiles for almost every time. The same constant bounds
the time slice norms required by the nonproduct source estimate. -/
theorem field_spatial_and_mixed_norms_of_regular
    {h δ C t M : ℝ} {K : ℕ → ℝ} {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
    {q q' : ℝ → Space → ℂ} {F G : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
    (hq : Measurable (Function.uncurry q)) (hq' : Measurable (Function.uncurry q')) :
    let μ := volume.restrict (Ioi t)
    let ρ := μ.prod (volume : Measure Space)
    let H := fun a : ℝ => h * Real.exp (-δ * a)
    let A := fieldTimeWeight h δ
    let V := fun a (x : Space) =>
      thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C (H a)
        (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x)
    let w := fun a x => V a x • q a x
    let w' := fun a x => (V a x * (japaneseBracket x + (H a)⁻¹)⁻¹) • q' a x
    let g := fun a => lpNorm (w a) 2 volume
    let f := fun a => A a * lpNorm (q a) 1 volume
    let B := (1 + fourierSobolevConstant * (2 + 80 * δ)) * M
    (∀ᵐ a ∂μ, ∀ i ∈ levels a, 0 ≤ Δ i a) →
    MemLp (Function.uncurry w) 2 ρ → MemLp (Function.uncurry w') 2 ρ →
    lpNorm (Function.uncurry w) 2 ρ + lpNorm (Function.uncurry w') 2 ρ ≤ M →
    AEStronglyMeasurable G μ →
    (∀ᵐ a ∂μ, F a =ᵐ[volume] fun x => (A a * fourierSobolevWeight x) • q a x) →
    (∀ᵐ a ∂μ, G a =ᵐ[volume] fun x =>
      (A a * fourierSobolevWeight x) • (q' a x + (80 * δ) • q a x)) →
    (∀ s a, t < s → s ≤ a → F a - F s = ∫ r in s..a, G r) →
    (∀ᵐ a ∂μ, Integrable (q a) ∧ MemLp (w a) 2 volume) ∧
    MemLp f 2 μ ∧ MemLp g 2 μ ∧
    lpNorm f 2 μ ≤ B ∧ lpNorm g 2 μ ≤ B ∧ (∀ᵐ a ∂μ, f a ≤ B) ∧
    MemLp f ∞ μ ∧
    lpNorm (Function.uncurry w) 2 ρ + max (lpNorm f 2 μ) (lpNorm f ∞ μ) ≤ B := by
  intro μ ρ H A V w w' g f B hΔ hw hw' hM hGm hFrep hGrep hp
  have hH : Measurable H := by dsimp only [H]; fun_prop
  have hj : Measurable (fun z : ℝ × Space => japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hV : Measurable (Function.uncurry V) :=
    (measurable_thresholdWeightOut_schedule_of_finite_levels levels K C hactive
      (by fun_prop) hH).mul
      (measurable_const.add ((((hH.comp measurable_fst).pow_const 5).mul hj).pow_const 4))
  have hW : Measurable (Function.uncurry w) := hV.smul hq
  have hW' : Measurable (Function.uncurry w') :=
    (hV.mul ((hj.add (hH.comp measurable_fst).inv).inv)).smul hq'
  obtain ⟨hs, hg, hgn⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hW hw
  obtain ⟨hs', hg', hgn'⟩ := memLp_slice_two_and_lpNorm_eq_of_prod hW' hw'
  let g' := fun a => lpNorm (w' a) 2 volume
  change lpNorm g 2 μ = lpNorm (Function.uncurry w) 2 ρ at hgn
  change lpNorm g' 2 μ = lpNorm (Function.uncurry w') 2 ρ at hgn'
  obtain ⟨hspace, hu, hun, hv, hvn, hf, hfn, _, _⟩ :=
    fieldControl_memLp_and_lpNorm_le hh hh₁ hδ ht hq hq' hΔ (hs.and hs') hg hg'
  have hGnorm := ae_norm_eq_lpNorm_slice hGrep
  have hG : MemLp G 2 μ := (memLp_norm_iff hGm).1 (hv.ae_eq hGnorm.symm)
  obtain ⟨P, hPF, hP, hPm⟩ := exists_closed_field_primitive hG hp
  have hPrep : ∀ᵐ a ∂μ,
      P a =ᵐ[volume] fun x => (A a * fourierSobolevWeight x) • q a x := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hFrep] with a ha hrep
    rw [hPF a ha]
    exact hrep
  have hPnorm := ae_norm_eq_lpNorm_slice hPrep
  have hPmem : MemLp P 2 μ := (memLp_norm_iff hPm).1 (hu.ae_eq hPnorm.symm)
  have hnorm_le {Y : ℝ → Lp ℂ 2 (volume : Measure Space)} {Y₀ : ℝ → ℝ}
      (hY : AEStronglyMeasurable Y μ) (hYeq : (fun a => ‖Y a‖) =ᵐ[μ] Y₀) :
      lpNorm Y 2 μ = lpNorm Y₀ 2 μ := by
    rw [← lpNorm_norm hY]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae hYeq)
  have hP₂ := (hnorm_le hPm hPnorm).le.trans hun
  have hG₂ := (hnorm_le hGm hGnorm).le.trans hvn
  have hCb := field_sobolev_constant_nonneg
  have hM' : lpNorm g 2 μ + lpNorm g' 2 μ ≤ M := by
    rwa [hgn, hgn']
  have hg₀ : 0 ≤ lpNorm g 2 μ := lpNorm_nonneg
  have hg'₀ : 0 ≤ lpNorm g' 2 μ := lpNorm_nonneg
  have hM₀ : 0 ≤ M := (add_nonneg hg₀ hg'₀).trans hM'
  have hδ₈₀ : 0 ≤ 80 * δ := mul_nonneg (by norm_num) hδ
  let S := fourierSobolevConstant * ((2 + 80 * δ) * M)
  have hS : 0 ≤ S := mul_nonneg hCb (mul_nonneg (by linarith) hM₀)
  have hgM : lpNorm g 2 μ ≤ M := (le_add_of_nonneg_right hg'₀).trans hM'
  have hUnif : ∀ᵐ a ∂μ, f a ≤ S := by
    have hPsum : lpNorm P 2 μ + lpNorm G 2 μ ≤ (2 + 80 * δ) * M := by
      calc
        _ ≤ lpNorm g 2 μ + (2 * lpNorm g' 2 μ + (80 * δ) * lpNorm g 2 μ) :=
          add_le_add hP₂ hG₂
        _ = (1 + 80 * δ) * lpNorm g 2 μ + 2 * lpNorm g' 2 μ := by ring
        _ ≤ (2 + 80 * δ) * lpNorm g 2 μ + (2 + 80 * δ) * lpNorm g' 2 μ :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith) hg₀)
            (mul_le_mul_of_nonneg_right (by linarith) hg'₀)
        _ = (2 + 80 * δ) * (lpNorm g 2 μ + lpNorm g' 2 μ) := by rw [mul_add]
        _ ≤ _ := mul_le_mul_of_nonneg_left hM' (by linarith)
    exact (field_fourierL1_timeSobolev_ae hh hPmem hG hP hPrep).mono fun _ ha =>
      ha.2.trans (mul_le_mul_of_nonneg_left hPsum hCb)
  have hfS : lpNorm f 2 μ ≤ S :=
    hfn.trans (mul_le_mul_of_nonneg_left (hgM.trans
      (le_mul_of_one_le_left hM₀ (by linarith))) hCb)
  have hfBound : ∀ᵐ a ∂μ, ‖f a‖ ≤ S := hUnif.mono fun a ha => by
    have hA : 0 ≤ A a := mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (mul_pos hh (Real.exp_pos _)).le _)
    rw [Real.norm_of_nonneg (mul_nonneg hA lpNorm_nonneg)]
    exact ha
  have hfTop : MemLp f ∞ μ := memLp_top_of_bound hf.aestronglyMeasurable S hfBound
  have hfTopS : lpNorm f ∞ μ ≤ S := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hfTop.aestronglyMeasurable, ← ENNReal.toReal_ofReal hS]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hfBound)
  have hB : M + S = B := by dsimp only [S, B]; ring
  have hSB : S ≤ B := hB ▸ le_add_of_nonneg_left hM₀
  have hMB : M ≤ B := hB ▸ le_add_of_nonneg_right hS
  refine ⟨hspace.mono (fun _ ha => ⟨ha.1, ha.2.1⟩), hf, hg, hfS.trans hSB, hgM.trans hMB,
    hUnif.mono (fun _ ha => ha.trans hSB), hfTop, ?_⟩
  rw [← hB]
  exact add_le_add (by simpa only [hgn] using hgM) (max_le hfS hfTopS)

end NLW
