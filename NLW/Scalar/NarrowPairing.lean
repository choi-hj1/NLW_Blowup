module

public import NLW.Scalar.FrozenSequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integrated pairing for a narrow Hill test

The time weight is included in the test before applying the integrated frozen
estimate. Skew-adjoint drift contributes through its commutator with the test.
-/

public section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "⟪" u ", " v "⟫" => inner ℂ u v
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)
local notation "Op" => E →L[ℂ] E

private theorem narrow_adjoint_real_smul (c : ℝ) (P : Op) :
    (c • P).adjoint = c • P.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, smul_apply,
    smul_apply, inner_smul_left_eq_smul, inner_smul_right_eq_smul,
    ContinuousLinearMap.adjoint_inner_right]

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private theorem narrow_memLp_lpNorm_le {a b C : ℝ} {Y W : ℝ → E}
    (hY : MemLp Y 2 (μ[a,b])) (hW : AEStronglyMeasurable W (μ[a,b]))
    (hC : 0 ≤ C) (hbound : ∀ t ∈ Ioc a b, ‖W t‖ ≤ C * ‖Y t‖) :
    MemLp W 2 (μ[a,b]) ∧ lpNorm W 2 (μ[a,b]) ≤ C * lpNorm Y 2 (μ[a,b]) := by
  have hdom : ∀ᵐ t ∂μ[a,b], ‖W t‖ ≤ C • ‖Y t‖ :=
    (ae_restrict_mem measurableSet_Ioc).mono hbound
  have hmajor := hY.norm.const_smul C
  refine ⟨hmajor.mono' hW hdom, ?_⟩
  calc
    _ ≤ lpNorm (C • fun t ↦ ‖Y t‖) 2 (μ[a,b]) :=
      ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae_real hW hdom)
    _ = _ := by
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hC,
        lpNorm_norm hY.aestronglyMeasurable]

/-- A narrow test with zero endpoint pairings gives an integrated
principal pairing of size at most a constant times `h ^ (1 / 2 : ℝ)`.
Here `T` is the fast test derivative, `R` is its slow derivative, and `L`
is the quantization of the principal symbol under test. The spatial bounds
control the frozen product error and the drift commutator separately.
The constant depends on the time-`L²` bounds for the field and residual
and on the operator bounds, and is independent of the interval length. -/
theorem norm_integral_narrow_principal_le {a b h : ℝ} (hab : a ≤ b) (hh : h ≤ 1)
    {H H' : ℝ → ℝ} {Y F : ℝ → E} {A B Q T R L : ℝ → Op}
    {CH CQ CR CP CB K : ℝ}
    (hCH : 0 ≤ CH) (hCQ : 0 ≤ CQ) (hCR : 0 ≤ CR) (hCP : 0 ≤ CP) (hCB : 0 ≤ CB)
    (hH : ∀ t ∈ uIcc a b, HasDerivAt H (H' t) t)
    (hHpos : ∀ t ∈ uIcc a b, 0 < H t)
    (hHh : ∀ t ∈ uIcc a b, H t ≤ h)
    (hH'size : ∀ t ∈ Ioc a b, |H' t| ≤ CH * H t)
    (hY : ∀ t ∈ uIcc a b, HasDerivAt Y
      ((H t)⁻¹ • (A t + B t) (Y t) + F t) t)
    (hQ : ∀ t ∈ uIcc a b, HasDerivAt Q ((H t)⁻¹ • T t + R t) t)
    (hend_a : ⟪Y a, H a • Q a (Y a)⟫ = 0)
    (hend_b : ⟪Y b, H b • Q b (Y b)⟫ = 0)
    (hBskew : ∀ t ∈ Ioc a b, (B t).adjoint = -B t)
    (hQsize : ∀ t ∈ Ioc a b, ‖Q t‖ ≤ CQ * H t ^ (-(1 / 100 : ℝ)))
    (hRsize : ∀ t ∈ Ioc a b, ‖R t‖ ≤ CR * H t ^ (-(1 / 100 : ℝ)))
    (hHmeas : AEStronglyMeasurable H (μ[a,b]))
    (hH'meas : AEStronglyMeasurable H' (μ[a,b]))
    (hQmeas : AEStronglyMeasurable Q (μ[a,b]))
    (hRmeas : AEStronglyMeasurable R (μ[a,b]))
    (hY₂ : MemLp Y 2 (μ[a,b])) (hF₂ : MemLp F 2 (μ[a,b]))
    (hL₂ : MemLp (fun t ↦ L t (Y t)) 2 (μ[a,b]))
    (hYsize : lpNorm Y 2 (μ[a,b]) ≤ K) (hFsize : lpNorm F 2 (μ[a,b]) ≤ K) :
    let P := fun t ↦ T t + (A t).adjoint.comp (Q t) + (Q t).comp (A t) - L t
    let C := fun t ↦ (Q t).comp (B t) - (B t).comp (Q t)
    AEStronglyMeasurable P (μ[a,b]) →
    AEStronglyMeasurable C (μ[a,b]) →
    (∀ t ∈ Ioc a b, ‖P t‖ ≤ CP * H t ^ (1 - 2 / 100 : ℝ)) →
    (∀ t ∈ Ioc a b, ‖C t‖ ≤ CB * H t ^ (1 - 2 / 100 : ℝ)) →
    ‖∫ t in a..b, ⟪Y t, L t (Y t)⟫‖ ≤
      (CP + CB + CR + (CH + 3) * CQ) * K ^ 2 * h ^ (1 / 2 : ℝ) := by
  intro P C hPmeas hCmeas hPsize hCsize
  let q := fun t ↦ H t • Q t
  let r := fun t ↦ H t • R t + H' t • Q t
  let g := fun t ↦ (H t)⁻¹ • (A t + B t)
  let s := h ^ (1 / 2 : ℝ)
  have hhpos : 0 < h := (hHpos b right_mem_uIcc).trans_le (hHh b right_mem_uIcc)
  have hs : 0 ≤ s := Real.rpow_nonneg hhpos.le _
  have hK : 0 ≤ K := lpNorm_nonneg.trans hYsize
  have htpos {t : ℝ} (ht : t ∈ Ioc a b) : 0 < H t :=
    hHpos t (Icc_subset_uIcc (Ioc_subset_Icc_self ht))
  have hrate {t p : ℝ} (ht : t ∈ Ioc a b) (hp : (1 / 2 : ℝ) ≤ p) :
      H t ^ p ≤ s := by
    have hth := hHh t (Icc_subset_uIcc (Ioc_subset_Icc_self ht))
    exact (Real.rpow_le_rpow_of_exponent_ge (htpos ht) (hth.trans hh) hp).trans
      (Real.rpow_le_rpow (htpos ht).le hth (by norm_num))
  have hweighted (t : ℝ) (ht : t ∈ Ioc a b) :
      H t * H t ^ (-(1 / 100 : ℝ)) ≤ s := by
    calc
      _ = H t ^ (1 + -(1 / 100) : ℝ) := by
        rw [Real.rpow_add (htpos ht), Real.rpow_one]
      _ ≤ _ := hrate ht (by norm_num)
  have hslow_bound {t : ℝ} (ht : t ∈ Ioc a b) {D : Op} {M : ℝ} (hM : 0 ≤ M)
      (hD : ‖D‖ ≤ M * H t ^ (-(1 / 100 : ℝ))) :
      ‖H t • D‖ ≤ M * s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (htpos ht)]
    calc
      _ ≤ H t * (M * H t ^ (-(1 / 100 : ℝ))) :=
        mul_le_mul_of_nonneg_left hD (htpos ht).le
      _ = M * (H t * H t ^ (-(1 / 100 : ℝ))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hweighted t ht) hM
  have htests : ∀ t ∈ Ioc a b, ‖q t‖ ≤ CQ * s ∧ ‖r t‖ ≤ (CR + CH * CQ) * s := by
    intro t ht
    refine ⟨hslow_bound ht hCQ (hQsize t ht), (norm_add_le _ _).trans ?_⟩
    have hderiv_bound : ‖H' t • Q t‖ ≤ CH * (CQ * s) := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (CH * H t) * ‖Q t‖ :=
          mul_le_mul_of_nonneg_right (hH'size t ht) (norm_nonneg _)
        _ = CH * ‖H t • Q t‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (htpos ht), mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hslow_bound ht hCQ (hQsize t ht)) hCH
    calc
      _ ≤ CR * s + CH * (CQ * s) :=
        add_le_add (hslow_bound ht hCR (hRsize t ht)) hderiv_bound
      _ = _ := by ring
  have hqderiv (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt q ((1 : ℝ)⁻¹ • T t + r t) t := by
    refine ((hH t ht).smul (hQ t ht)).congr_deriv ?_
    simp only [r, smul_add, smul_smul, mul_inv_cancel₀ (hHpos t ht).ne',
      inv_one, one_smul, add_assoc]
  let W := fun t ↦ (P t + C t) (Y t)
  have hWmeas : AEStronglyMeasurable W (μ[a,b]) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hPmeas.add hCmeas).prodMk hY₂.aestronglyMeasurable)
  obtain ⟨hW, hWsize⟩ :=
    narrow_memLp_lpNorm_le hY₂ hWmeas (mul_nonneg (add_nonneg hCP hCB) hs)
      (fun t ht ↦ by
        have hr := hrate ht (p := 1 - 2 / 100) (by norm_num)
        calc
          ‖W t‖ ≤ ‖P t + C t‖ * ‖Y t‖ := (P t + C t).le_opNorm _
          _ ≤ (CP * s + CB * s) * ‖Y t‖ :=
            mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
              (add_le_add ((hPsize t ht).trans (mul_le_mul_of_nonneg_left hr hCP))
                ((hCsize t ht).trans (mul_le_mul_of_nonneg_left hr hCB)))) (norm_nonneg _)
          _ = _ := by rw [add_mul CP CB s])
  have hdefect :
      (fun t ↦ T t (Y t) + (g t).adjoint (q t (Y t)) + q t (g t (Y t)) - L t (Y t))
        =ᵐ[μ[a,b]] W := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hleft : (g t).adjoint (q t (Y t)) = (A t + B t).adjoint (Q t (Y t)) := by
      simp only [g, q, narrow_adjoint_real_smul, smul_apply,
        ContinuousLinearMap.map_smul_of_tower, smul_smul, inv_mul_cancel₀ (htpos ht).ne', one_smul]
    have hright : q t (g t (Y t)) = Q t ((A t + B t) (Y t)) := by
      simp only [g, q, smul_apply, ContinuousLinearMap.map_smul_of_tower,
        smul_smul, mul_inv_cancel₀ (htpos ht).ne', one_smul]
    rw [hleft, hright]
    simp only [W, P, C, map_add, hBskew t ht, add_apply,
      sub_apply, ContinuousLinearMap.comp_apply,
      neg_apply]
    abel
  have hmain := norm_integral_frozen_principal_le (H := fun _ ↦ 1)
    (H' := fun _ ↦ 0) (A := g) (Q := q) (T := T) (R := r) (δ := 1)
    hab zero_le_one (mul_nonneg hCQ hs) (mul_nonneg (add_nonneg hCR (mul_nonneg hCH hCQ)) hs)
    (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) (fun _ _ ↦ one_ne_zero)
    (fun t ht ↦ by simpa only [inv_one, one_smul, g, smul_apply] using hY t ht)
    hqderiv (fun _ _ ↦ by norm_num) htests aestronglyMeasurable_const
    aestronglyMeasurable_const (hHmeas.smul hQmeas)
    ((hHmeas.smul hRmeas).add (hH'meas.smul hQmeas)) hY₂ hF₂ hL₂
    (hW.ae_eq hdefect.symm)
  have hnorm_defect :
      lpNorm (fun t ↦ T t (Y t) + (g t).adjoint (q t (Y t)) + q t (g t (Y t)) -
        L t (Y t)) 2 (μ[a,b]) = lpNorm W 2 (μ[a,b]) :=
    congrArg ENNReal.toReal (eLpNorm_congr_ae (p := 2) hdefect)
  rw [hnorm_defect] at hmain
  simp only [q, smul_apply, one_smul, hend_a, hend_b, sub_zero, norm_zero,
    zero_add, one_mul, mul_one] at hmain
  calc
    _ ≤ K * (((CP + CB) * s) * K + (CQ * s + (CR + CH * CQ) * s) * K +
        2 * (CQ * s) * K) := by
      refine hmain.trans (mul_le_mul ?_ ?_ ?_ ?_)
      · exact hYsize
      · exact add_le_add (add_le_add
          (hWsize.trans (mul_le_mul_of_nonneg_left hYsize (mul_nonneg (add_nonneg hCP hCB) hs)))
          (mul_le_mul_of_nonneg_left hYsize (by positivity)))
          (mul_le_mul_of_nonneg_left hFsize (by positivity))
      · exact add_nonneg (add_nonneg lpNorm_nonneg (mul_nonneg (by positivity) lpNorm_nonneg))
          (mul_nonneg (by positivity) lpNorm_nonneg)
      · exact hK
    _ = _ := by dsimp only [s]; ring

omit [CompleteSpace E] in
/-- The integrated real pairing in the operator-first convention is bounded
by the norm of the complex pairing in the opposite convention. -/
theorem abs_integral_real_inner_le_norm_integral_inner {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → E} (hf : MemLp f 2 (μ[a,b])) (hg : MemLp g 2 (μ[a,b])) :
    |∫ t in a..b, (Inner.rclikeToReal ℂ E).inner (g t) (f t)| ≤
      ‖∫ t in a..b, ⟪f t, g t⟫‖ := by
  have hmeas : AEStronglyMeasurable (fun t ↦ ⟪f t, g t⟫) (μ[a,b]) :=
    continuous_inner.comp_aestronglyMeasurable
      (hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hprod := hf.norm.integrable_mul hg.norm
  have hint : IntervalIntegrable (fun t ↦ ⟪f t, g t⟫) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hprod.mono' hmeas (Filter.Eventually.of_forall (fun t ↦ norm_inner_le_norm (f t) (g t))))
  simp_rw [real_inner_eq_re_inner ℂ, inner_re_symm (g _) (f _), intervalIntegral.intervalIntegral_re hint]
  exact Complex.abs_re_le_norm _

end NLW
