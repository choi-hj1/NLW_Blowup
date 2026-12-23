module

public import NLW.Statement
public import NLW.Scalar.ShiftWeight
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Weighted bounds for the Fourier representation of a Weyl operator -/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal

/-- The frequency weight of order `s` is continuous for every real order. -/
theorem continuous_japaneseBracket_rpow (s : ℝ) :
    Continuous (fun x : Space ↦ japaneseBracket x ^ s) :=
  lipschitzWith_japaneseBracket.continuous.rpow_const
    (fun x ↦ Or.inl (japaneseBracket_pos x).ne')

private theorem rpow_le_mul_rpow_of_le_both {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≤ c * b) (hba : b ≤ c * a)
    (s : ℝ) : a ^ s ≤ c ^ |s| * b ^ s := by
  by_cases hs : 0 ≤ s
  · rw [abs_of_nonneg hs, ← Real.mul_rpow hc.le hb.le]
    exact Real.rpow_le_rpow ha.le hab hs
  · have hs' : s ≤ 0 := le_of_lt (lt_of_not_ge hs)
    rw [abs_of_nonpos hs', Real.rpow_neg hc.le, ← Real.inv_rpow hc.le, ← Real.mul_rpow (inv_nonneg.mpr hc.le) hb.le,
      ← div_eq_inv_mul]
    exact Real.rpow_le_rpow_of_nonpos (div_pos hb hc)
      ((div_le_iff₀ hc).2 (by simpa only [mul_comm] using hba)) hs'

private theorem japaneseBracket_add_rpow_le (x z : Space) (s : ℝ) :
    japaneseBracket (x + z) ^ s ≤ (2 * japaneseBracket z) ^ |s| * japaneseBracket x ^ s := by
  refine rpow_le_mul_rpow_of_le_both (japaneseBracket_pos _) (japaneseBracket_pos _)
    (mul_pos (by norm_num) (japaneseBracket_pos _)) (japaneseBracket_add_le_mul x z) ?_ s
  simpa only [add_neg_cancel_right, japaneseBracket_neg] using japaneseBracket_add_le_mul (x + z) (-z)

private theorem japaneseBracket_half_shift_rpow_le (x z : Space) (s : ℝ) :
    japaneseBracket (x + (1 / 2 : ℝ) • z) ^ s ≤
      (2 * japaneseBracket z) ^ |s| * japaneseBracket x ^ s := by
  have hnorm : ‖(1 / 2 : ℝ) • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_of_le_one_left (norm_nonneg z) (by norm_num)
  refine (japaneseBracket_add_rpow_le x _ s).trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (japaneseBracket_pos x).le _))
  apply Real.rpow_le_rpow (mul_nonneg (by norm_num) (japaneseBracket_pos _).le) _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold japaneseBracket
  exact Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) _)

private theorem lintegral_mul_rpow_two_le {μ : Measure Space} {w g : Space → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hg : AEMeasurable g μ) :
    (∫⁻ z, w z * g z ∂μ) ^ (2 : ℝ) ≤ (∫⁻ z, w z ∂μ) * ∫⁻ z, w z * g z ^ (2 : ℝ) ∂μ := by
  have hs (z : Space) : (w z ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = w z := by
    rw [← ENNReal.rpow_mul]
    norm_num
  have ht (z : Space) : w z ^ (1 / 2 : ℝ) * w z ^ (1 / 2 : ℝ) = w z := by
    rw [← sq, ← ENNReal.rpow_natCast, Nat.cast_ofNat, hs]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun z ↦ w z ^ (1 / 2 : ℝ)) (g := fun z ↦ w z ^ (1 / 2 : ℝ) * g z)
    (hw.pow_const _) ((hw.pow_const _).mul hg)
  simp only [Pi.mul_apply, ← mul_assoc, ht,
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), hs] at h
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).2 at h
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_one] at h

private theorem eLpNorm_rpow_two (u : Space → ℂ) (hu : AEStronglyMeasurable u volume) :
    eLpNorm u 2 volume ^ (2 : ℝ) = ∫⁻ x, ‖u x‖ₑ ^ (2 : ℝ) := by
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top hu,
    ENNReal.toReal_ofNat, ← lintegral_rpow_eNorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2)]

private theorem quasiMeasurePreserving_sub (μ : Measure Space) [SFinite μ] :
    QuasiMeasurePreserving (fun p : Space × Space ↦ p.1 - p.2)
      ((volume : Measure Space).prod μ) volume :=
  Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume μ).quasiMeasurePreserving

/-- Integrating a jointly measurable kernel dominated by a nonnegative shift weight
times a translated `L²` profile gives an `L²` function. The kernel is integrable in the
shift for almost every output, and the bound is linear in the mass of the shift weight. -/
theorem memLp_integral_of_norm_le_shift {μ : Measure Space} [SFinite μ]
    {K : Space → Space → ℂ} {B : Space → ℝ} {g : Space → ℂ}
    (hK : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure Space).prod μ))
    (hB : Integrable B μ) (hB₀ : ∀ᵐ z ∂μ, 0 ≤ B z) (hg : MemLp g 2 volume)
    (hdom : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ z ∂μ, ‖K x z‖ ≤ B z * ‖g (x - z)‖) :
    (∀ᵐ x ∂(volume : Measure Space), Integrable (K x) μ) ∧
      MemLp (fun x ↦ ∫ z, K x z ∂μ) 2 volume ∧
      lpNorm (fun x ↦ ∫ z, K x z ∂μ) 2 volume ≤ (∫ z, B z ∂μ) * lpNorm g 2 volume := by
  let w : Space → ℝ≥0∞ := fun z ↦ ‖B z‖ₑ
  let q : Space → ℝ≥0∞ := fun x ↦ ‖g x‖ₑ
  let M : ℝ≥0∞ := ∫⁻ z, w z ∂μ
  let S : Space → ℝ≥0∞ := fun x ↦ ∫⁻ z, w z * q (x - z) ^ (2 : ℝ) ∂μ
  let u : Space → ℂ := fun x ↦ ∫ z, K x z ∂μ
  have hw : AEMeasurable w μ := hB.aestronglyMeasurable.eNorm
  have hq : AEMeasurable q volume := hg.aestronglyMeasurable.eNorm
  have hM : M < ⊤ := hasFiniteIntegral_iff_eNorm.mp hB.hasFiniteIntegral
  have hu : AEStronglyMeasurable u volume := hK.integral_prod_right'
  have hprod : AEMeasurable (fun p : Space × Space ↦ w p.2 * q (p.1 - p.2) ^ (2 : ℝ))
      ((volume : Measure Space).prod μ) :=
    hw.comp_snd.mul ((hq.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ)).pow_const _)
  have hS : AEMeasurable S volume := hprod.lintegral_prod_right'
  have htotal : (∫⁻ x, S x) = M * eLpNorm g 2 volume ^ (2 : ℝ) := by
    rw [eLpNorm_rpow_two g hg.aestronglyMeasurable]
    change (∫⁻ x, ∫⁻ z, w z * q (x - z) ^ (2 : ℝ) ∂μ) = M * ∫⁻ x, q x ^ (2 : ℝ)
    have hinner (z : Space) :
        (∫⁻ x, w z * q (x - z) ^ (2 : ℝ)) = w z * ∫⁻ x, q x ^ (2 : ℝ) := by
      have hshift : AEMeasurable (fun x ↦ q (x - z) ^ (2 : ℝ)) volume :=
        (hq.comp_quasiMeasurePreserving (measurePreserving_sub_right volume z).quasiMeasurePreserving).pow_const _
      rw [lintegral_const_mul'' _ hshift, lintegral_sub_right_eq_self (fun x ↦ q x ^ (2 : ℝ))]
    rw [lintegral_lintegral_swap hprod]
    simp_rw [hinner]
    exact lintegral_mul_const'' _ hw
  have hcs : ∀ᵐ x ∂(volume : Measure Space),
      (∫⁻ z, ‖K x z‖ₑ ∂μ) ^ (2 : ℝ) ≤ M * S x := by
    have hshift :=
      (hq.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ)).aestronglyMeasurable.prodMk_left
    filter_upwards [hdom, hshift] with x hx hqx
    refine (ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by norm_num)).trans
      (lintegral_mul_rpow_two_le hw hqx.aemeasurable)
    filter_upwards [hx, hB₀] with z hz hz₀
    simpa only [w, q, ← ofReal_norm, Real.norm_of_nonneg hz₀, ENNReal.ofReal_mul hz₀] using
      ENNReal.ofReal_le_ofReal hz
  have hbound : eLpNorm u 2 volume ≤ M * eLpNorm g 2 volume := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2), eLpNorm_rpow_two u hu,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ ∫⁻ x, M * S x := by
        apply lintegral_mono_ae
        filter_upwards [hcs] with x hx
        exact (ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) (by norm_num)).trans hx
      _ = _ := by
        rw [lintegral_const_mul'' _ hS, htotal, ← mul_assoc, ← sq, ← ENNReal.rpow_natCast]
        rfl
  have hgfinite : eLpNorm g 2 volume ^ (2 : ℝ) < ⊤ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg.eLpNorm_ne_top
  have hmass : M = ENNReal.ofReal (∫ z, B z ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hB hB₀]
    apply lintegral_congr_ae
    filter_upwards [hB₀] with z hz
    change ‖B z‖ₑ = ENNReal.ofReal (B z)
    rw [← ofReal_norm, Real.norm_of_nonneg hz]
  refine ⟨?_, (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0)).2
    (hbound.trans_lt (ENNReal.mul_lt_top hM hg.eLpNorm_lt_top)), ?_⟩
  · have hSfinite : ∀ᵐ x ∂(volume : Measure Space), S x < ⊤ :=
      ae_lt_top' hS ((htotal.trans_lt (ENNReal.mul_lt_top hM hgfinite)).ne)
    filter_upwards [hSfinite, hcs, hK.prodMk_left] with x hx hcx hmx
    exact ⟨hmx, hasFiniteIntegral_iff_eNorm.mpr
      ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
        (hcx.trans_lt (ENNReal.mul_lt_top hM hx)))⟩
  · have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hM.ne hg.eLpNorm_ne_top) hbound
    rwa [toReal_eLpNorm, hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg_of_ae hB₀),
      toReal_eLpNorm] at h

/-- The Fourier representative of the Weyl operator given by its shift amplitudes. -/
@[expose] noncomputable def weylShiftIntegral (μ : Measure Space)
    (q : Space → Space → ℂ) (v : Space → ℂ) (ξ : Space) : ℂ :=
  ∫ z, q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z) ∂μ

private theorem memLp_weylShiftIntegral_of_sFinite {μ : Measure Space} [SFinite μ]
    {q : Space → Space → ℂ} {A : Space → ℝ} {v : Space → ℂ} (r j : ℝ)
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ x, ‖q z x‖ ≤ A z * japaneseBracket x ^ j)
    (hmoment : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ (|r - j| + |j|)) μ)
    (hv : MemLp (fun ξ ↦ japaneseBracket ξ ^ r • v ξ) 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z)) μ) ∧
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (r - j) • weylShiftIntegral μ q v ξ) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ (r - j) • weylShiftIntegral μ q v ξ) 2 volume ≤
        (∫ z, A z * (2 * japaneseBracket z) ^ (|r - j| + |j|) ∂μ) *
          lpNorm (fun ξ ↦ japaneseBracket ξ ^ r • v ξ) 2 volume := by
  let K (ξ z : Space) := japaneseBracket ξ ^ (r - j) •
    (q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z))
  let B (z : Space) := A z * (2 * japaneseBracket z) ^ (|r - j| + |j|)
  have hvₘ : AEStronglyMeasurable v volume := by
    have hm : AEStronglyMeasurable (fun x : Space ↦ (japaneseBracket x ^ r)⁻¹) volume :=
      ((continuous_japaneseBracket_rpow r).inv₀
      (fun x ↦ (Real.rpow_pos_of_pos (japaneseBracket_pos x) r).ne')).aestronglyMeasurable
    refine (hm.smul hv.aestronglyMeasurable).congr (.of_forall fun x ↦ ?_)
    exact inv_smul_smul₀ (Real.rpow_pos_of_pos (japaneseBracket_pos x) r).ne' (v x)
  have hK : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure Space).prod μ) := by
    have hmid : Measurable (fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2)) :=
      measurable_snd.prodMk (measurable_fst.sub (measurable_snd.fun_const_smul _))
    change AEStronglyMeasurable
      (fun p : Space × Space ↦ japaneseBracket p.1 ^ (r - j) •
        (q p.2 (p.1 - (1 / 2 : ℝ) • p.2) * v (p.1 - p.2))) _
    exact ((continuous_japaneseBracket_rpow (r - j)).measurable.comp measurable_fst).aestronglyMeasurable.smul
      ((hq.comp hmid).aestronglyMeasurable.mul
        (hvₘ.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ)))
  have hA₀ : ∀ᵐ z ∂μ, 0 ≤ A z := hA.mono fun z hz ↦
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hz 0)) (Real.rpow_pos_of_pos (japaneseBracket_pos _) _)
  have hB₀ : ∀ᵐ z ∂μ, 0 ≤ B z := hA₀.mono fun z hz ↦
    mul_nonneg hz (Real.rpow_nonneg (mul_nonneg (by norm_num) (japaneseBracket_pos z).le) _)
  have hdom : ∀ᵐ ξ ∂(volume : Measure Space), ∀ᵐ z ∂μ,
      ‖K ξ z‖ ≤ B z * ‖japaneseBracket (ξ - z) ^ r • v (ξ - z)‖ := by
    refine .of_forall fun ξ ↦ ?_
    filter_upwards [hA, hA₀] with z hz hz₀
    have hξ : ξ - z + z = ξ := sub_add_cancel ξ z
    have hmid : ξ - z + (1 / 2 : ℝ) • z = ξ - (1 / 2 : ℝ) • z := by
      have hhalf : (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = z := by
        rw [← add_smul]
        norm_num
      calc
        ξ - z + (1 / 2 : ℝ) • z = ξ - ((1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z) + (1 / 2 : ℝ) • z :=
          congrArg (fun y : Space ↦ ξ - y + (1 / 2 : ℝ) • z) hhalf.symm
        _ = _ := by rw [← sub_sub, sub_add_cancel]
    have hout := japaneseBracket_add_rpow_le (ξ - z) z (r - j)
    have hqmid := japaneseBracket_half_shift_rpow_le (ξ - z) z j
    rw [hξ] at hout
    rw [hmid] at hqmid
    have hp (x : Space) (s : ℝ) : 0 ≤ japaneseBracket x ^ s :=
      (Real.rpow_pos_of_pos (japaneseBracket_pos x) s).le
    have hc : 0 < 2 * japaneseBracket z := mul_pos (by norm_num) (japaneseBracket_pos z)
    simp only [K, norm_smul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hp _ _)]
    calc
      _ ≤ ((2 * japaneseBracket z) ^ |r - j| * japaneseBracket (ξ - z) ^ (r - j)) *
          (A z * ((2 * japaneseBracket z) ^ |j| * japaneseBracket (ξ - z) ^ j) * ‖v (ξ - z)‖) := by
        apply mul_le_mul hout _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (Real.rpow_nonneg hc.le _) (hp _ _))
        exact mul_le_mul_of_nonneg_right ((hz _).trans (mul_le_mul_of_nonneg_left hqmid hz₀))
          (norm_nonneg _)
      _ = _ := by
        dsimp [B]
        have hin := Real.rpow_add (japaneseBracket_pos (ξ - z)) (r - j) j
        rw [sub_add_cancel] at hin
        rw [Real.rpow_add hc, hin]
        ring
  obtain ⟨hi, hmem, hnorm⟩ := memLp_integral_of_norm_le_shift hK hmoment hB₀ hv hdom
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hi] with ξ hξ
    have hweight : japaneseBracket ξ ^ (r - j) ≠ 0 :=
      (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).ne'
    simpa only [K, inv_smul_smul₀ hweight] using hξ.fun_smul (japaneseBracket ξ ^ (r - j))⁻¹
  · simpa only [K, integral_smul, weylShiftIntegral] using hmem
  · simpa only [K, B, integral_smul, weylShiftIntegral] using hnorm

/-- An amplitude of order `j` maps the Fourier representatives of `H^r` to those of
`H^(r-j)`. The shift majorant needs a moment of order `|r-j| + |j|`.
The shift measure can be arbitrary, including one with atoms. The defining shift
integral is absolutely integrable at almost every output frequency. -/
theorem memLp_weylShiftIntegral {μ : Measure Space}
    {q : Space → Space → ℂ} {A : Space → ℝ} {v : Space → ℂ} (r j : ℝ)
    (hq : Measurable (Function.uncurry q))
    (hA : ∀ᵐ z ∂μ, ∀ x, ‖q z x‖ ≤ A z * japaneseBracket x ^ j)
    (hmoment : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ (|r - j| + |j|)) μ)
    (hv : MemLp (fun ξ ↦ japaneseBracket ξ ^ r • v ξ) 2 volume) :
    (∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z)) μ) ∧
      MemLp (fun ξ ↦ japaneseBracket ξ ^ (r - j) • weylShiftIntegral μ q v ξ) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ (r - j) • weylShiftIntegral μ q v ξ) 2 volume ≤
        (∫ z, A z * (2 * japaneseBracket z) ^ (|r - j| + |j|) ∂μ) *
          lpNorm (fun ξ ↦ japaneseBracket ξ ^ r • v ξ) 2 volume := by
  let B (z : Space) := A z * (2 * japaneseBracket z) ^ (|r - j| + |j|)
  obtain ⟨t, ht, hB, htμ⟩ := hmoment.aefinStronglyMeasurable.exists_set_sigmaFinite
  let _ : SigmaFinite (μ.restrict t) := htμ
  obtain ⟨hi, hmem, hnorm⟩ := memLp_weylShiftIntegral_of_sFinite r j hq
    (ae_restrict_of_ae (s := t) hA) hmoment.integrableOn hv
  have hqzero : ∀ᵐ z ∂μ.restrict tᶜ, ∀ x, q z x = 0 := by
    filter_upwards [hB, ae_restrict_of_ae (s := tᶜ) hA] with z hz hqz x
    change B z = 0 at hz
    have hAz : A z = 0 := (mul_eq_zero.mp hz).resolve_right
      (Real.rpow_pos_of_pos (mul_pos (by norm_num) (japaneseBracket_pos z)) _).ne'
    apply norm_le_zero_iff.mp
    simpa only [hAz, zero_mul] using hqz x
  have hk (ξ : Space) : (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z)) =ᵐ[μ.restrict tᶜ] 0 := by
    filter_upwards [hqzero] with z hz
    simp only [hz, zero_mul, Pi.zero_apply]
  have hweyl : weylShiftIntegral (μ.restrict t) q v = weylShiftIntegral μ q v := by
    funext ξ
    rw [weylShiftIntegral, weylShiftIntegral, ← integral_indicator ht]
    exact integral_congr_ae (indicator_ae_eq_of_restrict_compl_ae_eq_zero ht (hk ξ))
  have hmass : (∫ z, B z ∂μ.restrict t) = ∫ z, B z ∂μ := by
    rw [← integral_indicator ht]
    exact integral_congr_ae (indicator_ae_eq_of_restrict_compl_ae_eq_zero ht hB)
  change _ ≤ (∫ z, B z ∂μ.restrict t) * _ at hnorm
  rw [hweyl] at hmem hnorm
  rw [hmass] at hnorm
  refine ⟨?_, hmem, hnorm⟩
  filter_upwards [hi] with ξ hξ
  exact (integrable_indicator_iff ht).mpr hξ |>.congr
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero ht (hk ξ))

end NLW
