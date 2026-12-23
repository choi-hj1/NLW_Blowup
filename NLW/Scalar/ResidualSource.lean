module

public import NLW.Scalar.SourceNorm
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import NLW.Scalar.NonproductSource
import NLW.Scalar.SliceMeasurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-! # Decay of the residual in the source norm

The spatial residual estimate of Section 9.4 yields an exponentially decaying majorant for the
time-weighted slice norm. Integrating its square gives a bound uniform in the start of the
half-line.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- An exponential majorant on a half-line gives time (L^2) membership
and the norm bound obtained by integrating the square of the majorant. -/
theorem memLp_two_and_lpNorm_le_of_exponential_tail
    {E : Type*} [NormedAddCommGroup E] {u : ℝ → E} {t M κ : ℝ}
    (hκ : 0 < κ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioi t)))
    (hbound : ∀ᵐ a ∂volume.restrict (Ioi t), ‖u a‖ ≤ M * Real.exp (-κ * a)) :
    MemLp u 2 (volume.restrict (Ioi t)) ∧
      lpNorm u 2 (volume.restrict (Ioi t)) ≤
        Real.sqrt (M ^ 2 * (Real.exp (-(2 * κ) * t) / (2 * κ))) := by
  let μ := volume.restrict (Ioi t)
  let g := fun a : ℝ => M * Real.exp (-κ * a)
  have hcoef : -(2 * κ) < 0 := neg_lt_zero.mpr (mul_pos two_pos hκ)
  have hsq (a : ℝ) : g a ^ 2 = M ^ 2 * Real.exp (-(2 * κ) * a) := by
    change (M * Real.exp (-κ * a)) ^ 2 = _
    rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
    rw [show -κ * a + -κ * a = -(2 * κ) * a by ring]
  have hgcont : Continuous g := by dsimp only [g]; fun_prop
  have hgmeas : AEStronglyMeasurable g μ := hgcont.aestronglyMeasurable
  have hg : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq hgmeas).2
    simpa only [hsq] using (integrableOn_exp_mul_Ioi hcoef t).const_mul (M ^ 2)
  have hgnorm : lpNorm g 2 μ = Real.sqrt (M ^ 2 * (Real.exp (-(2 * κ) * t) / (2 * κ))) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hgmeas]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, Real.norm_eq_abs, hsq]
    rw [integral_const_mul, integral_exp_mul_Ioi hcoef, neg_div_neg_eq, Real.sqrt_eq_rpow,
      one_div]
  refine ⟨hg.mono' hu hbound, ?_⟩
  rw [← hgnorm, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real hu hbound)

private theorem sourceTimeWeight_mul_scale_le_one {H : ℝ → ℝ} {a : ℝ}
    (hpos : 0 < H a) (hle : H a ≤ 1) : sourceTimeWeight H a * H a ≤ 1 := by
  have hi : 1 ≤ (H a)⁻¹ := (one_le_inv₀ hpos).2 hle
  have hlog : 0 ≤ Real.log (H a)⁻¹ := Real.log_nonneg hi
  have hweight : sourceTimeWeight H a ≤ (H a)⁻¹ := calc
    _ ≤ ((H a)⁻¹) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hlog (Real.log_le_self (inv_nonneg.mpr hpos.le)) (by norm_num)
    _ ≤ ((H a)⁻¹) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hi (by norm_num)
    _ = _ := Real.rpow_one _
  exact (mul_le_mul_of_nonneg_right hweight hpos.le).trans_eq (inv_mul_cancel₀ hpos.ne')

/-- For the residual of Section 9.4, the weighted slice norm belongs to time (L^2), the comparison
profile and both source terms belong to joint (L^2), and the source norm tends to zero as the
initial time tends to infinity. The explicit bound uses (L^{1/4}H le 1) on the late half-line.
-/
theorem residual_source_memLp_and_tendsto
    {h δ C D t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}
    {R : ℝ × Space → ℂ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hD : 0 ≤ D)
    (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
    (hR : Measurable R) :
    let H := fun a : ℝ => h * Real.exp (-δ * a)
    let F₀ := fun a : ℝ => 100 * δ * a
    let W := sourcePlusWeight levels K Δ F₀ H C
    let f := sourceFullExponent levels Δ F₀
    let U := fun z : ℝ × Space => (W z * d4 (H z.1) (japaneseBracket z.2)) • R z
    let P := sourceD4Profile H W R
    let μ := fun t : ℝ => volume.restrict (Ioi t)
    let ρ := fun t => (μ t).prod (volume : Measure Space)
    let Q := fun t : ℝ => Real.sqrt ((D * h ^ 179) ^ 2 *
      (Real.exp (-(2 * (79 * δ)) * t) / (2 * (79 * δ))))
    (∀ᵐ a ∂μ t₀, MemLp (fun x => U (a, x)) 2 volume ∧
      lpNorm (fun x => U (a, x)) 2 volume ≤ D * Real.exp (100 * δ * a) * H a ^ 180) →
    (∀ᵐ a ∂μ t₀, ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ)) →
    (∀ t ≥ t₀, MemLp (fun a => lpNorm (fun x => P (a, x)) 2 volume) 2 (μ t) ∧
      MemLp P 2 (ρ t) ∧ MemLp (sourceX0Profile H W R) 2 (ρ t) ∧
      MemLp (sourceLowProfile H W R) 2 (ρ t) ∧
      MemLp (sourceHighProfile H f R) 2 (ρ t) ∧ sourceX (ρ t) H f W R ≤ 2 * Q t) ∧
    Tendsto (fun t => sourceX (ρ t) H f W R) atTop (𝓝 0) := by
  intro H F₀ W f U P μ ρ Q hslice hcap
  have hH : Measurable H := by dsimp only [H]; fun_prop
  have hHpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hH₁ (a : ℝ) (ha : 0 ≤ a) : H a ≤ 1 := by
    have he : Real.exp (-δ * a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hδ.le ha))
    exact (mul_le_of_le_one_right hh.le he).trans hh₁
  have hF₀ : Measurable F₀ := by dsimp only [F₀]; fun_prop
  have hW : Measurable W :=
    measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive hF₀ hH
  have hj : Measurable (fun z : ℝ × Space => japaneseBracket z.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hd : Measurable (fun z : ℝ × Space => d4 (H z.1) (japaneseBracket z.2)) :=
    measurable_const.add ((((hH.comp measurable_fst).pow_const 5).mul hj).pow_const 4)
  have hT : Measurable (sourceTimeWeight H) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp hH.inv)
  have hP : Measurable P :=
    (hT.comp measurable_fst).smul ((hW.mul hd).smul hR)
  let Y := fun a => lpNorm (fun x => P (a, x)) 2 volume
  have hY : Measurable Y :=
    measurable_lpNorm_slice (f := fun a x => P (a, x)) hP 2
  have hdecay (a : ℝ) :
      D * Real.exp (100 * δ * a) * H a ^ 179 =
        (D * h ^ 179) * Real.exp (-(79 * δ) * a) := by
    calc
      _ = (D * h ^ 179) * (Real.exp (100 * δ * a) * Real.exp (179 * (-δ * a))) := by
        dsimp only [H]
        have hp : Real.exp (-δ * a) ^ 179 = Real.exp (179 * (-δ * a)) := by
          simpa only [Nat.cast_ofNat] using (Real.exp_natCast_mul 179 (-δ * a)).symm
        rw [mul_pow, hp]
        ac_rfl
      _ = _ := by
        rw [← Real.exp_add, show 100 * δ * a + 179 * (-δ * a) = -(79 * δ) * a by ring]
  have htail (t : ℝ) (ht : t₀ ≤ t) :
      MemLp Y 2 (μ t) ∧ MemLp P 2 (ρ t) ∧ MemLp (sourceX0Profile H W R) 2 (ρ t) ∧
        MemLp (sourceLowProfile H W R) 2 (ρ t) ∧ MemLp (sourceHighProfile H f R) 2 (ρ t) ∧
        sourceX (ρ t) H f W R ≤ 2 * Q t := by
    have hμ : μ t ≤ μ t₀ := Measure.restrict_mono (fun _ ha => ht.trans_lt ha) le_rfl
    have hlate : ∀ᵐ a ∂μ t, a ∈ Ioi t := ae_restrict_mem measurableSet_Ioi
    have hscale : ∀ᵐ a ∂μ t, 0 < H a ∧ H a ≤ 1 :=
      hlate.mono fun a ha => ⟨hHpos a, hH₁ a (ht₀.trans (ht.trans ha.le))⟩
    have hslice_t : ∀ᵐ a ∂μ t, MemLp (fun x => U (a, x)) 2 volume ∧
        lpNorm (fun x => U (a, x)) 2 volume ≤ D * Real.exp (100 * δ * a) * H a ^ 180 :=
      ae_mono hμ hslice
    have hsliceP : ∀ᵐ a ∂μ t, MemLp (fun x => P (a, x)) 2 volume :=
      hslice_t.mono fun a ha => ha.1.const_smul (sourceTimeWeight H a)
    have hYbound : ∀ᵐ a ∂μ t, ‖Y a‖ ≤ (D * h ^ 179) * Real.exp (-(79 * δ) * a) := by
      filter_upwards [hscale, hslice_t] with a ha hs
      have hT₀ : 0 ≤ sourceTimeWeight H a :=
        Real.rpow_nonneg (Real.log_nonneg ((one_le_inv₀ ha.1).2 ha.2)) _
      change ‖lpNorm (sourceTimeWeight H a • (fun x => U (a, x))) 2 volume‖ ≤ _
      rw [Real.norm_of_nonneg lpNorm_nonneg, lpNorm_const_smul, coe_nnNorm,
        Real.norm_of_nonneg hT₀, ← hdecay]
      calc
        _ ≤ sourceTimeWeight H a * (D * Real.exp (100 * δ * a) * H a ^ 180) :=
          mul_le_mul_of_nonneg_left hs.2 hT₀
        _ = (sourceTimeWeight H a * H a) * (D * Real.exp (100 * δ * a) * H a ^ 179) := by
          rw [show (180 : ℕ) = 179 + 1 by decide, pow_succ]
          ac_rfl
        _ ≤ _ := mul_le_of_le_one_left
          (mul_nonneg (mul_nonneg hD (Real.exp_pos _).le) (pow_nonneg ha.1.le _))
          (sourceTimeWeight_mul_scale_le_one ha.1 ha.2)
    obtain ⟨hYmem, hYnorm⟩ :=
      memLp_two_and_lpNorm_le_of_exponential_tail (t := t) (mul_pos (by norm_num) hδ)
        hY.aestronglyMeasurable hYbound
    obtain ⟨hPmem, hPnorm⟩ := memLp_prod_two_and_lpNorm_eq_of_slice hP hsliceP hYmem
    have hcap_t : ∀ᵐ a ∂μ t, ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ) :=
      ae_mono hμ hcap
    have hthreshold : ∀ᵐ a ∂μ t, ∀ i ∈ levels a, C⁻¹ * K i ≤ (H a)⁻¹ := by
      filter_upwards [hscale, hcap_t] with a ha hk i hi
      exact source_threshold_le_inv_of_le_log_rpow hC ha.1 ha.2 (hk i hi)
    have hfst : QuasiMeasurePreserving Prod.fst (ρ t) (μ t) := Measure.quasiMeasurePreserving_fst
    obtain ⟨h0, hhigh, hX⟩ := sourceX_le_two_of_memLp_d4 levels K Δ C hH hF₀ hactive
      hR.aestronglyMeasurable (hfst.ae hscale) (hfst.ae hthreshold) hPmem
    refine ⟨hYmem, hPmem, h0, memLp_sourceLowProfile hH h0, hhigh, hX.trans ?_⟩
    change 2 * lpNorm P 2 (ρ t) ≤ 2 * Q t
    rw [hPnorm]
    exact mul_le_mul_of_nonneg_left hYnorm two_pos.le
  refine ⟨htail, ?_⟩
  have hrate : 0 < 2 * (79 * δ) := mul_pos two_pos (mul_pos (by norm_num) hδ)
  have hexp : Tendsto (fun t : ℝ => Real.exp (-(2 * (79 * δ)) * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate)
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have hbase := (hexp.div_const (2 * (79 * δ))).const_mul ((D * h ^ 179) ^ 2)
    simpa only [Function.comp_def, zero_div, mul_zero, Real.sqrt_zero, Q] using
      (Real.continuous_sqrt.tendsto _).comp hbase
  apply squeeze_zero' (Eventually.of_forall fun _ => add_nonneg lpNorm_nonneg lpNorm_nonneg)
    ((eventually_ge_atTop t₀).mono fun t ht => (htail t ht).2.2.2.2.2)
  simpa only [mul_zero] using hQ.const_mul (2 : ℝ)

end NLW
