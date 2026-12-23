module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.BackwardSlope

import NLW.Scalar.NonproductSource
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The terminal potential estimate

The last two backward wave weights of Lemma 9.8 absorb the coefficient loss and give a quadratic
gain in the scale at the initial time.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal

section Slices

variable {T : Type*} [MeasurableSpace T] {μ : Measure T}

private theorem lpNorm_two_prod_smul_eq_slice {f : T × Space → ℂ} (hf : Measurable f)
    {w : T → ℝ} (hw : Measurable w) (hwpos : ∀ᵐ a ∂μ, 0 < w a)
    (h : MemLp (fun z ↦ w z.1 • f z) 2 (μ.prod volume)) :
    lpNorm (fun z ↦ w z.1 • f z) 2 (μ.prod volume) =
      lpNorm (fun a ↦ w a * lpNorm (fun ξ ↦ f (a, ξ)) 2 volume) 2 μ := by
  have hm : Measurable (fun z ↦ w z.1 • f z) := (hw.comp measurable_fst).smul hf
  obtain ⟨hs, ht⟩ := (memLp_two_prod_iff_slice hm).mp h
  rw [(memLp_prod_two_and_lpNorm_eq_of_slice hm hs ht).2]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  filter_upwards [hwpos] with a ha
  change lpNorm (w a • (fun ξ ↦ f (a, ξ))) 2 volume = _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg ha.le]

/-- A spatial L² bound with a time-dependent cost propagates to joint L²
if the ratio of time weights absorbs that cost. Both original spatial
slices are square integrable almost everywhere. -/
theorem memLp_two_prod_smul_and_lpNorm_le_of_slice
    {f g : T × Space → ℂ} (hf : Measurable f) (hg : Measurable g)
    {U V cost : T → ℝ} (hU : Measurable U) (hV : Measurable V)
    (hUpos : ∀ᵐ a ∂μ, 0 < U a) (hVpos : ∀ᵐ a ∂μ, 0 < V a)
    {K : ℝ} (hK : 0 ≤ K)
    (hcost : ∀ᵐ a ∂μ, V a * cost a ≤ K * U a)
    (hin : MemLp (fun z ↦ U z.1 • f z) 2 (μ.prod volume))
    (hspace : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ f (a, ξ)) 2 volume →
      MemLp (fun ξ ↦ g (a, ξ)) 2 volume ∧
        lpNorm (fun ξ ↦ g (a, ξ)) 2 volume ≤ cost a *
          lpNorm (fun ξ ↦ f (a, ξ)) 2 volume) :
    (∀ᵐ a ∂μ, MemLp (fun ξ ↦ f (a, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ g (a, ξ)) 2 volume) ∧
    MemLp (fun z ↦ V z.1 • g z) 2 (μ.prod volume) ∧
    lpNorm (fun z ↦ V z.1 • g z) 2 (μ.prod volume) ≤
      K * lpNorm (fun z ↦ U z.1 • f z) 2 (μ.prod volume) := by
  let F := fun a ↦ U a * lpNorm (fun ξ ↦ f (a, ξ)) 2 volume
  let G := fun a ↦ V a * lpNorm (fun ξ ↦ g (a, ξ)) 2 volume
  obtain ⟨hfs, hFt⟩ := (memLp_two_prod_smul_iff_slice hf hU hUpos).mp hin
  have hgs := hfs.mp hspace
  have hGm : Measurable G :=
    hV.mul (measurable_lpNorm_slice (f := fun a ξ ↦ g (a, ξ)) hg 2)
  have hmajor : MemLp (K • F) 2 μ := hFt.const_smul K
  have hle : ∀ᵐ a ∂μ, ‖G a‖ ≤ ‖(K • F) a‖ := by
    filter_upwards [hgs, hcost, hUpos, hVpos] with a ha hc hu hv
    change ‖V a * lpNorm (fun ξ ↦ g (a, ξ)) 2 volume‖ ≤ ‖K * F a‖
    rw [Real.norm_of_nonneg (mul_nonneg hv.le lpNorm_nonneg),
      Real.norm_of_nonneg (mul_nonneg hK (mul_nonneg hu.le lpNorm_nonneg))]
    calc
      _ ≤ V a * (cost a * lpNorm (fun ξ ↦ f (a, ξ)) 2 volume) :=
        mul_le_mul_of_nonneg_left ha.2 hv.le
      _ = (V a * cost a) * lpNorm (fun ξ ↦ f (a, ξ)) 2 volume := by rw [mul_assoc]
      _ ≤ (K * U a) * lpNorm (fun ξ ↦ f (a, ξ)) 2 volume :=
        mul_le_mul_of_nonneg_right hc lpNorm_nonneg
      _ = K * F a := by rw [mul_assoc]
  have hGt := hmajor.mono hGm.aestronglyMeasurable hle
  have hout := (memLp_two_prod_smul_iff_slice hg hV hVpos).mpr
    ⟨hgs.mono fun _ ha ↦ ha.1, hGt⟩
  refine ⟨hfs.and (hgs.mono fun _ ha ↦ ha.1), hout, ?_⟩
  rw [lpNorm_two_prod_smul_eq_slice hg hV hVpos hout,
    lpNorm_two_prod_smul_eq_slice hf hU hUpos hin]
  have hnorm : lpNorm G 2 μ ≤ lpNorm (K • F) 2 μ :=
    ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hGm.aestronglyMeasurable hle)
  rwa [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hK] at hnorm

end Slices

/-- The inverse-order fourth-power multiplier splits into the two Sobolev
orders used in the potential estimate. -/
theorem inv_mul_d4_eq {H lam : ℝ} (hlam : lam ≠ 0) :
    lam⁻¹ * d4 H lam = lam ^ (-1 : ℤ) + H ^ (20 : ℕ) * lam ^ (3 : ℤ) := by
  change lam⁻¹ * d4 H lam = lam ^ (-1 : ℤ) + H ^ (20 : ℕ) * lam ^ ((3 : ℕ) : ℤ)
  rw [d4, zpow_neg_one, zpow_natCast]
  field_simp

private theorem measurable_terminal_wave_weight {h δ γ : ℝ} {A t : ℕ → ℝ}
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (l : ℤ) :
    Measurable (backwardWaveWeight h δ γ A t l) := by
  have hH : Measurable (sourceScheduleScale h δ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hL : Measurable (sourceTimeWeight (sourceScheduleScale h δ)) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp hH.inv)
  have hf := (Real.continuous_exp.comp
    (contDiff_smoothLevelLimit γ (ν := δ / 32) ht hA).continuous).measurable
  exact (hL.mul hf).mul (hH.pow_const l)

private theorem backwardWaveWeight_mul_zpow {h δ γ : ℝ} {A t : ℕ → ℝ}
    {a : ℝ} (hH : sourceScheduleScale h δ a ≠ 0) (l r : ℤ) :
    backwardWaveWeight h δ γ A t l a * sourceScheduleScale h δ a ^ r =
      backwardWaveWeight h δ γ A t (l + r) a := by
  unfold backwardWaveWeight
  rw [mul_assoc, ← zpow_add₀ hH]

/-- The last two weighted solution bounds in (9.36) give the terminal potential bound with constant
2CB, where C is the spatial multiplication constant and B is the common constant in the weighted
solution bounds. The coefficient profile represents the spatial Fourier transform of χ𝒱, so
multiplication acts by spatial convolution. The input and product Sobolev slices and the final
weighted product slice are square integrable on a common full-measure set. -/
theorem terminal_potential_memLp_and_lpNorm_le
    {h δ γ a₀ C B N : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ha₀ : Real.log h / δ ≤ a₀)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop) (hC : 0 ≤ C)
    {c z : ℝ → Space → ℂ}
    (hc : Measurable (Function.uncurry c)) (hz : Measurable (Function.uncurry z)) :
    let H := sourceScheduleScale h δ
    let U := backwardWaveWeight h δ γ A t
    let μ := volume.restrict (Ioi a₀)
    let v : ℝ → Space → ℂ := fun a ↦ complexConvolution (c a) (z a)
    let S := fun (j : ℤ) (f : ℝ → Space → ℂ) (a : ℝ) (ξ : Space) ↦
      japaneseBracket ξ ^ j • f a ξ
    let W := fun (j l : ℤ) (f : ℝ → Space → ℂ) (p : ℝ × Space) ↦
      U l p.1 • S j f p.1 p.2
    let P := fun p : ℝ × Space ↦
      (U 0 p.1 * (japaneseBracket p.2)⁻¹ * d4 (H p.1) (japaneseBracket p.2)) • v p.1 p.2
    (∀ᵐ a ∂μ, ∀ j ∈ ({-1, 3} : Finset ℤ), MemLp (S j z a) 2 volume →
      MemLp (S j v a) 2 volume ∧
        lpNorm (S j v a) 2 volume ≤ C * H a ^ (-2 : ℤ) * lpNorm (S j z a) 2 volume) →
    MemLp (W (-1) (-4) z) 2 (μ.prod volume) →
    lpNorm (W (-1) (-4) z) 2 (μ.prod volume) ≤ B * N →
    MemLp (W 3 16 z) 2 (μ.prod volume) →
    lpNorm (W 3 16 z) 2 (μ.prod volume) ≤ B * N →
    (∀ᵐ a ∂μ, MemLp (S (-1) z a) 2 volume ∧ MemLp (S 3 z a) 2 volume ∧
      MemLp (S (-1) v a) 2 volume ∧ MemLp (S 3 v a) 2 volume ∧
      MemLp (fun ξ ↦ W (-1) (-4) z (a, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ W 3 16 z (a, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ W (-1) 0 v (a, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ W 3 20 v (a, ξ)) 2 volume ∧
      MemLp (fun ξ ↦ P (a, ξ)) 2 volume) ∧
    MemLp P 2 (μ.prod volume) ∧ lpNorm P 2 (μ.prod volume) ≤ 2 * C * B * H a₀ ^ 2 * N := by
  intro H U μ v S W P hspace hm₁ hb₁ hm₃ hb₃
  have hv : Measurable (Function.uncurry v) := measurable_complexConvolution hc hz
  have hS (j : ℤ) {f : ℝ → Space → ℂ} (hf : Measurable (Function.uncurry f)) :
      Measurable (Function.uncurry (S j f)) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const j).smul hf
  have hH (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have htail : ∀ᵐ a ∂μ, a ∈ Ioi a₀ := ae_restrict_mem measurableSet_Ioi
  have hU (l : ℤ) : Measurable (U l) := measurable_terminal_wave_weight ht hA l
  have hUpos (l : ℤ) : ∀ᵐ a ∂μ, 0 < U l a :=
    htail.mono fun _ ha ↦ backwardWaveWeight_pos hh hδ (ha₀.trans_lt (mem_Ioi.mp ha))
  have hshift (l r : ℤ) (a : ℝ) : U l a * H a ^ r = U (l + r) a :=
    backwardWaveWeight_mul_zpow (hH a).ne' l r
  have hcost (l : ℤ) : ∀ᵐ a ∂μ,
      U (l + 4) a * (C * H a ^ (-2 : ℤ)) ≤ (C * H a₀ ^ 2) * U l a := by
    filter_upwards [htail, hUpos l] with a ha hu
    have hscale : H a ≤ H a₀ :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (mem_Ioi.mp ha).le (neg_nonpos.mpr hδ.le))) hh.le
    have hpow := pow_le_pow_left₀ (hH a).le hscale 2
    have hcancel : U (l + 4) a * H a ^ (-2 : ℤ) = U l a * H a ^ (2 : ℕ) := by
      rw [hshift (l + 4) (-2) a, ← zpow_natCast, hshift l ((2 : ℕ) : ℤ) a]
      rw [show l + 4 + (-2 : ℤ) = l + ((2 : ℕ) : ℤ) by ring]
    calc
      _ = C * (U l a * H a ^ 2) := by rw [← hcancel]; ring
      _ ≤ C * (U l a * H a₀ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hu.le) hC
      _ = _ := by ring
  have hK : 0 ≤ C * H a₀ ^ 2 := mul_nonneg hC (sq_nonneg _)
  have hbound (j l : ℤ) (hj : j ∈ ({-1, 3} : Finset ℤ))
      (hm : MemLp (W j l z) 2 (μ.prod volume)) :
      (∀ᵐ a ∂μ, MemLp (S j z a) 2 volume ∧ MemLp (S j v a) 2 volume) ∧
      MemLp (W j (l + 4) v) 2 (μ.prod volume) ∧
      lpNorm (W j (l + 4) v) 2 (μ.prod volume) ≤
        (C * H a₀ ^ 2) * lpNorm (W j l z) 2 (μ.prod volume) :=
    memLp_two_prod_smul_and_lpNorm_le_of_slice (hS j hz) (hS j hv) (hU l) (hU (l + 4))
      (hUpos l) (hUpos (l + 4)) hK (hcost l) hm (hspace.mono fun _ ha ↦ ha j hj)
  obtain ⟨hs₁, hp₁, hn₁⟩ := hbound (-1) (-4) (by simp) hm₁
  obtain ⟨hs₃, hp₃, hn₃⟩ := hbound 3 16 (by simp) hm₃
  change MemLp (W (-1) 0 v) 2 (μ.prod volume) at hp₁
  change MemLp (W 3 20 v) 2 (μ.prod volume) at hp₃
  have hsplit : P = W (-1) 0 v + W 3 20 v := by
    funext p
    have h20 : U 0 p.1 * H p.1 ^ (20 : ℕ) = U 20 p.1 := by
      rw [← zpow_natCast]
      exact hshift 0 20 p.1
    change (U 0 p.1 * (japaneseBracket p.2)⁻¹ * d4 (H p.1) (japaneseBracket p.2)) • v p.1 p.2 =
      U 0 p.1 • (japaneseBracket p.2 ^ (-1 : ℤ) • v p.1 p.2) +
      U 20 p.1 • (japaneseBracket p.2 ^ (3 : ℤ) • v p.1 p.2)
    rw [mul_assoc, inv_mul_d4_eq (japaneseBracket_pos p.2).ne', mul_add, add_smul,
      smul_smul, smul_smul, ← mul_assoc, h20]
  refine ⟨?_, hsplit ▸ (hp₁.add hp₃), ?_⟩
  · filter_upwards [hs₁, hs₃] with a h₁ h₃
    have hv₁ := h₁.2.const_smul (U 0 a)
    have hv₃ := h₃.2.const_smul (U 20 a)
    refine ⟨h₁.1, h₃.1, h₁.2, h₃.2, h₁.1.const_smul (U (-4) a),
      h₃.1.const_smul (U 16 a), hv₁, hv₃, ?_⟩
    rw [hsplit]
    exact hv₁.add hv₃
  · rw [hsplit]
    calc
      _ ≤ lpNorm (W (-1) 0 v) 2 (μ.prod volume) + lpNorm (W 3 20 v) 2 (μ.prod volume) :=
        lpNorm_add_le hp₁ (by norm_num)
      _ ≤ (C * H a₀ ^ 2) * (B * N) + (C * H a₀ ^ 2) * (B * N) :=
        add_le_add (hn₁.trans (mul_le_mul_of_nonneg_left hb₁ hK))
          (hn₃.trans (mul_le_mul_of_nonneg_left hb₃ hK))
      _ = _ := by ring

end NLW
