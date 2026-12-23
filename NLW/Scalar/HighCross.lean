module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cross pairings for opposite diagonal frequencies

For an inverse-order test, as in the proof of (8.23), differentiation of the pairing of the two
signs produces two copies of the order-zero test. The estimate uses only symmetry of the frequency
on the tested vectors, the two applied composition errors, and the tested lower-order terms.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexInnerProductSpace ENNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- Differentiate the inverse-order cross pairing. The minus frequency in the
first slot becomes a plus by conjugate linearity. Symmetry is used on the minus
field and the tested plus field, which suffices for a frequency defined on a
proper domain. -/
theorem hasDerivAt_high_cross_pairing
    {u v : ℝ → E} {B : ℝ → E →L[ℂ] E} {t : ℝ} {B' : E →L[ℂ] E}
    {Λ : E → E} {rPlus rMinus q : E}
    (hu : HasDerivAt u (Complex.I • Λ (u t) + rPlus) t)
    (hv : HasDerivAt v ((-Complex.I) • Λ (v t) + rMinus) t)
    (hB : HasDerivAt B B' t)
    (hΛ : ⟪Λ (v t), B t (u t)⟫ = ⟪v t, Λ (B t (u t))⟫) :
    HasDerivAt (fun s => ⟪v s, B s (u s)⟫)
      ((2 * Complex.I) * ⟪v t, q⟫ +
        (⟪v t, ((Complex.I • (B t (Λ (u t)) - q) +
          Complex.I • (Λ (B t (u t)) - q)) + B' (u t)) + B t rPlus⟫ +
          ⟪rMinus, B t (u t)⟫)) t := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have hBR : HasDerivAt (fun s => R (B s)) (R B') t :=
    R.hasFDerivAt.comp_hasDerivAt t hB
  have hBu : HasDerivAt (fun s => B s (u s))
      (B' (u t) + B t (Complex.I • Λ (u t) + rPlus)) t := hBR.clm_apply hu
  have h := hv.inner ℂ hBu
  convert h using 1
  simp only [map_add, map_smul, inner_add_right, inner_add_left, inner_sub_right,
    inner_smul_right, inner_smul_left, map_neg, Complex.conj_I, neg_neg, hΛ]
  ring

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem integrable_high_cross_inner
    {μ : Measure ℝ} {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun t => ⟪f t, g t⟫) μ := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
  rw [hft, hgt]

omit [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
private theorem norm_integral_high_cross_inner_le
    {μ : Measure ℝ} {f g : ℝ → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ‖∫ t, ⟪f t, g t⟫ ∂μ‖ ≤ lpNorm f 2 μ * lpNorm g 2 μ := by
  have heq : inner ℂ (hf.toLp f) (hg.toLp g) = ∫ t, ⟪f t, g t⟫ ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with t hft hgt
    rw [hft, hgt]
  rw [← heq, ← toReal_eLpNorm, ← toReal_eLpNorm, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact norm_inner_le_norm _ _

/-- Integrated cross-pairing estimate. Its right side consists of endpoint
bounds and time-L² bounds for the tested errors. The target vector q(t) is the
order-zero test applied to u(t), and the two differences from it are the
applied errors for BΛ and ΛB. -/
theorem two_mul_norm_integral_high_cross_pairing_le
    {a b : ℝ} (hab : a ≤ b)
    {u v rPlus rMinus q : ℝ → E} {B B' : ℝ → E →L[ℂ] E} {Λ : ℝ → E → E}
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (Complex.I • Λ t (u t) + rPlus t) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v ((-Complex.I) • Λ t (v t) + rMinus t) t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t)
    (hΛ : ∀ t ∈ Icc a b, ⟪Λ t (v t), B t (u t)⟫ = ⟪v t, Λ t (B t (u t))⟫) :
    let μ := volume.restrict (Ioc a b)
    let e₁ := fun t => B t (Λ t (u t)) - q t
    let e₂ := fun t => Λ t (B t (u t)) - q t
    let d := fun t => B' t (u t)
    let p := fun t => B t (rPlus t)
    let w := fun t => B t (u t)
    MemLp v 2 μ → MemLp q 2 μ → MemLp rMinus 2 μ → MemLp w 2 μ →
    MemLp e₁ 2 μ → MemLp e₂ 2 μ → MemLp d 2 μ → MemLp p 2 μ →
    2 * ‖∫ t in a..b, ⟪v t, q t⟫‖ ≤
      ‖v b‖ * ‖w b‖ + ‖v a‖ * ‖w a‖ +
        lpNorm v 2 μ * (lpNorm e₁ 2 μ + lpNorm e₂ 2 μ + lpNorm d 2 μ + lpNorm p 2 μ) +
        lpNorm rMinus 2 μ * lpNorm w 2 μ := by
  intro μ e₁ e₂ d p w hv₂ hq₂ hr₂ hw₂ he₁ he₂ hd hp
  let f := fun t => ⟪v t, w t⟫
  let g := fun t => ⟪v t, q t⟫
  let e := ((Complex.I • e₁ + Complex.I • e₂) + d) + p
  let k := fun t => ⟪v t, e t⟫
  let l := fun t => ⟪rMinus t, w t⟫
  have heI₁ := he₁.const_smul Complex.I
  have heI₂ := he₂.const_smul Complex.I
  have he : MemLp e 2 μ := ((heI₁.add heI₂).add hd).add hp
  have hg : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (integrable_high_cross_inner hv₂ hq₂)
  have hk : IntervalIntegrable k volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (integrable_high_cross_inner hv₂ he)
  have hl : IntervalIntegrable l volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (integrable_high_cross_inner hr₂ hw₂)
  have hderiv (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt f ((2 * Complex.I) * g t + (k t + l t)) t :=
    hasDerivAt_high_cross_pairing (hu t ht) (hv t ht) (hB t ht) (hΛ t ht)
  have hgi := hg.const_mul (2 * Complex.I)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (uIcc_of_le hab ▸ ht)) (hgi.add (hk.add hl))
  rw [intervalIntegral.integral_add hgi (hk.add hl), intervalIntegral.integral_add hk hl,
    intervalIntegral.integral_const_mul] at hFTC
  have heq : (2 * Complex.I) * (∫ t in a..b, g t) =
      f b - f a - ((∫ t in a..b, k t) + ∫ t in a..b, l t) :=
    eq_sub_of_add_eq hFTC
  have hnorm : ‖(2 : ℂ) * Complex.I‖ = 2 := by
    rw [norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hp₂ : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have heBound :
      lpNorm e 2 μ ≤ lpNorm e₁ 2 μ + lpNorm e₂ 2 μ + lpNorm d 2 μ + lpNorm p 2 μ := by
    calc
      lpNorm e 2 μ ≤ lpNorm ((Complex.I • e₁ + Complex.I • e₂) + d) 2 μ + lpNorm p 2 μ :=
        lpNorm_add_le ((heI₁.add heI₂).add hd) (g := p) hp₂
      _ ≤ lpNorm (Complex.I • e₁ + Complex.I • e₂) 2 μ + lpNorm d 2 μ + lpNorm p 2 μ :=
        add_le_add (lpNorm_add_le (heI₁.add heI₂) (g := d) hp₂) le_rfl
      _ ≤ _ := by
        have hi := lpNorm_add_le heI₁ (g := Complex.I • e₂) hp₂
        simp only [lpNorm_const_smul, coe_nnNorm, Complex.norm_I, one_mul] at hi
        exact add_le_add (add_le_add hi le_rfl) le_rfl
  have hkBound : ‖∫ t in a..b, k t‖ ≤ lpNorm v 2 μ * lpNorm e 2 μ := by
    rw [intervalIntegral.integral_of_le hab]
    exact norm_integral_high_cross_inner_le hv₂ he
  have hlBound : ‖∫ t in a..b, l t‖ ≤ lpNorm rMinus 2 μ * lpNorm w 2 μ := by
    rw [intervalIntegral.integral_of_le hab]
    exact norm_integral_high_cross_inner_le hr₂ hw₂
  calc
    2 * ‖∫ t in a..b, g t‖ = ‖(2 * Complex.I) * ∫ t in a..b, g t‖ := by rw [norm_mul, hnorm]
    _ = ‖f b - f a - ((∫ t in a..b, k t) + ∫ t in a..b, l t)‖ := by rw [heq]
    _ ≤ (‖f b‖ + ‖f a‖) + (‖∫ t in a..b, k t‖ + ‖∫ t in a..b, l t‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_add_le _ _))
    _ ≤ _ := by
      rw [add_assoc (‖v b‖ * ‖w b‖ + ‖v a‖ * ‖w a‖)]
      exact add_le_add (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        (add_le_add (hkBound.trans (mul_le_mul_of_nonneg_left heBound lpNorm_nonneg)) hlBound)

/-- The time-integrated pairing against the order-zero test tends to zero as
the applied inverse-order errors and endpoint test norms tend to zero. A
uniform bound is sufficient for the minus field and its lower-order forcing.
The conclusion holds along any filter used to take the high-frequency limit. -/
theorem tendsto_integral_high_cross_pairing_zero
    {ι : Type*} {F : Filter ι} {a b M : ℝ} (hab : a ≤ b)
    {u v rPlus rMinus q : ι → ℝ → E}
    {B B' : ι → ℝ → E →L[ℂ] E} {Λ : ι → ℝ → E → E}
    (hu : ∀ j t, t ∈ Icc a b → HasDerivAt (u j) (Complex.I • Λ j t (u j t) + rPlus j t) t)
    (hv : ∀ j t, t ∈ Icc a b → HasDerivAt (v j) ((-Complex.I) • Λ j t (v j t) + rMinus j t) t)
    (hB : ∀ j t, t ∈ Icc a b → HasDerivAt (B j) (B' j t) t)
    (hΛ : ∀ j t, t ∈ Icc a b →
      ⟪Λ j t (v j t), B j t (u j t)⟫ = ⟪v j t, Λ j t (B j t (u j t))⟫) :
    let μ := volume.restrict (Ioc a b)
    let e₁ := fun j t => B j t (Λ j t (u j t)) - q j t
    let e₂ := fun j t => Λ j t (B j t (u j t)) - q j t
    let d := fun j t => B' j t (u j t)
    let p := fun j t => B j t (rPlus j t)
    let w := fun j t => B j t (u j t)
    let N := fun f : ℝ → E => lpNorm f 2 μ
    (∀ j, MemLp (v j) 2 μ) → (∀ j, MemLp (q j) 2 μ) →
    (∀ j, MemLp (rMinus j) 2 μ) → (∀ j, MemLp (w j) 2 μ) →
    (∀ j, MemLp (e₁ j) 2 μ) → (∀ j, MemLp (e₂ j) 2 μ) →
    (∀ j, MemLp (d j) 2 μ) → (∀ j, MemLp (p j) 2 μ) →
    (∀ᶠ j in F, ‖v j a‖ ≤ M ∧ ‖v j b‖ ≤ M ∧ N (v j) ≤ M ∧ N (rMinus j) ≤ M) →
    Tendsto (fun j => ‖w j a‖) F (𝓝 0) →
    Tendsto (fun j => ‖w j b‖) F (𝓝 0) →
    Tendsto (fun j => N (w j)) F (𝓝 0) →
    Tendsto (fun j => N (e₁ j)) F (𝓝 0) →
    Tendsto (fun j => N (e₂ j)) F (𝓝 0) →
    Tendsto (fun j => N (d j)) F (𝓝 0) →
    Tendsto (fun j => N (p j)) F (𝓝 0) →
    Tendsto (fun j => ∫ t in a..b, ⟪v j t, q j t⟫) F (𝓝 0) := by
  intro μ e₁ e₂ d p w N hv₂ hq₂ hr₂ hw₂ he₁ he₂ hd hp hM hwa hwb hw h₁ h₂ hd₀ hp₀
  let errors := fun j => N (e₁ j) + N (e₂ j) + N (d j) + N (p j)
  let bound := fun j => (M * ‖w j b‖ + M * ‖w j a‖ + M * errors j + M * N (w j)) / 2
  have herrors : Tendsto errors F (𝓝 0) := by
    simpa only [add_zero] using ((h₁.add h₂).add hd₀).add hp₀
  have hbound : Tendsto bound F (𝓝 0) := by
    have hsum := (((hwb.const_mul M).add (hwa.const_mul M)).add (herrors.const_mul M)).add
      (hw.const_mul M)
    simpa only [mul_zero, add_zero, zero_div] using hsum.div_const 2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbound
  filter_upwards [hM] with j hj
  obtain ⟨hva, hvb, hvj, hrj⟩ := hj
  have herrorsNonneg : 0 ≤ errors j :=
    add_nonneg (add_nonneg (add_nonneg lpNorm_nonneg lpNorm_nonneg) lpNorm_nonneg) lpNorm_nonneg
  have hquant := two_mul_norm_integral_high_cross_pairing_le hab
    (hu j) (hv j) (hB j) (hΛ j) (hv₂ j) (hq₂ j) (hr₂ j) (hw₂ j) (he₁ j) (he₂ j) (hd j) (hp j)
  change ‖∫ t in a..b, ⟪v j t, q j t⟫‖ ≤ bound j
  apply (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
  rw [mul_comm _ 2]
  exact hquant.trans (add_le_add (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hvb (norm_nonneg _))
      (mul_le_mul_of_nonneg_right hva (norm_nonneg _)))
    (mul_le_mul_of_nonneg_right hvj herrorsNonneg))
    (mul_le_mul_of_nonneg_right hrj lpNorm_nonneg))

end NLW
