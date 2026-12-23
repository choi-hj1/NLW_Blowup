module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar radial multiplier weight

The angular position enters only through the nonnegative scalar multiplying the cutoff.
The radial coordinate is `r`, with `deriv ξ = A` in the weight calculations.
-/

public section

open Set Filter

namespace NLW

/-- The scalar term added to the denominator of the radial localization factor.
In the multiplier, `p = ε^(2*N₀) * d_*^2`. -/
@[expose] noncomputable def radialWeightCutoff (p ε : ℝ) (ψ ξ : ℝ → ℝ) (r : ℝ) : ℝ :=
  p * (ψ (ξ r) * Real.exp ((2 - 2 * ε ^ 3) * ξ r))

/-- The radial localization factor, including the constant weight when the cutoff term vanishes. -/
@[expose] noncomputable def radialWeightRho (z : ℝ → ℝ) (r : ℝ) : ℝ :=
  (1 + z r)⁻¹

/-- The multiplier weight with scalar prefactor `c = λ * ε^2 / 2`. -/
@[expose] noncomputable def radialWeight (c rc : ℝ) (z γ₀ : ℝ → ℝ) (r : ℝ) : ℝ :=
  c * radialWeightRho z r * Real.exp (-(∫ u in r..rc, γ₀ u))

/-- The logarithmic radial derivative of the multiplier weight. -/
@[expose] noncomputable def radialWeightGamma (c rc : ℝ) (z γ₀ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (radialWeight c rc z γ₀) r / radialWeight c rc z γ₀ r

/-- The multiplier is positive for a positive normalization and nonnegative cutoff term. -/
theorem radial_weight_pos {c rc r : ℝ} {z γ₀ : ℝ → ℝ} (hc : 0 < c) (hz : 0 ≤ z r) :
    0 < radialWeight c rc z γ₀ r :=
  mul_pos (mul_pos hc (inv_pos.mpr (by linarith))) (Real.exp_pos _)

/-- Differentiating the cutoff and the integral in the exponential gives the logarithmic slope. -/
theorem radial_weight_gamma_eq {c rc r z₁ : ℝ} {z γ₀ : ℝ → ℝ}
    (hc : 0 < c) (hz : 0 ≤ z r) (hz₁ : HasDerivAt z z₁ r) (hγ₀ : Continuous γ₀) :
    radialWeightGamma c rc z γ₀ r = γ₀ r - z₁ / (1 + z r) := by
  have hd : 0 < 1 + z r := by linarith
  have hI := intervalIntegral.integral_hasDerivAt_left
    (hγ₀.intervalIntegrable r rc) hγ₀.stronglyMeasurable.stronglyMeasurableAtFilter
    hγ₀.continuousAt
  have hρ := (hz₁.const_add 1).inv hd.ne'
  have ht := (hρ.const_mul c).mul hI.neg.exp
  unfold radialWeightGamma
  rw [show deriv (radialWeight c rc z γ₀) r = _ from ht.deriv]
  unfold radialWeight radialWeightRho
  simp only [Pi.inv_apply, Pi.neg_apply, neg_neg]
  field_simp [hc.ne', hd.ne', (Real.exp_pos _).ne']
  ring

/-- The cutoff contribution to the slope has derivative given by the quotient rule. -/
theorem hasDerivAt_radial_weight_gamma {c rc r z₂ g₁ : ℝ} {z γ₀ : ℝ → ℝ}
    (hc : 0 < c) (hz : ∀ s, 0 ≤ z s) (hzd : Differentiable ℝ z)
    (hz₂ : HasDerivAt (deriv z) z₂ r) (hγ₀ : Continuous γ₀)
    (hg₁ : HasDerivAt γ₀ g₁ r) :
    HasDerivAt (radialWeightGamma c rc z γ₀)
      (g₁ - z₂ / (1 + z r) + (deriv z r / (1 + z r)) ^ 2) r := by
  have hden : 0 < 1 + z r := by linarith [hz r]
  have h := hg₁.sub (hz₂.div ((hzd r).hasDerivAt.const_add 1) hden.ne')
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · exact radial_weight_gamma_eq hc (hz s) (hzd s).hasDerivAt hγ₀
  · field_simp [hden.ne']
    ring

/-- A lower bound for the scalar multiplier potential in terms of the slope, its gap
from `2 * B`, and its radial derivative. -/
theorem radial_weight_potential_lower {B γ γr Q L G D : ℝ}
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hγ : L ≤ γ) (hgap : G ≤ 2 * B - γ)
    (hγr : γr ≤ D) (hQ : 0 ≤ Q) :
    L * G / 2 - D / 2 ≤ B * γ - γ ^ 2 / 2 - γr / 2 + Q := by
  have hprod := mul_le_mul hγ hgap hG (hL.trans hγ)
  nlinarith only [hprod, hγr, hQ]

/-- For a scalar localization term, small first and second radial derivatives give
explicit perturbation bounds for the slope and its derivative. -/
theorem radial_weight_gamma_perturbation {c rc r z₂ g₁ E : ℝ} {z γ₀ : ℝ → ℝ}
    (hc : 0 < c) (hz : ∀ s, 0 ≤ z s) (hzd : Differentiable ℝ z)
    (hz₂ : HasDerivAt (deriv z) z₂ r) (hγ₀ : Continuous γ₀)
    (hg₁ : HasDerivAt γ₀ g₁ r) (hE : E ≤ 1)
    (h₁ : |deriv z r| ≤ E) (h₂ : |z₂| ≤ E) :
    |radialWeightGamma c rc z γ₀ r - γ₀ r| ≤ E ∧
    |deriv (radialWeightGamma c rc z γ₀) r - g₁| ≤ 2 * E := by
  have hden : 1 ≤ 1 + z r := by linarith [hz r]
  have hpos : 0 < 1 + z r := by linarith
  have hnonneg := (abs_nonneg _).trans h₁
  have hdiv (v : ℝ) : |v / (1 + z r)| ≤ |v| := by
    rw [abs_div, abs_of_pos hpos]
    exact div_le_self (abs_nonneg _) hden
  have hsmall := (hdiv (deriv z r)).trans h₁
  constructor
  · rw [radial_weight_gamma_eq hc (hz r) (hzd r).hasDerivAt hγ₀]
    rw [sub_sub_cancel_left, abs_neg]
    exact hsmall
  · rw [(hasDerivAt_radial_weight_gamma hc hz hzd hz₂ hγ₀ hg₁).deriv]
    rw [show g₁ - z₂ / (1 + z r) + (deriv z r / (1 + z r)) ^ 2 - g₁ =
        -(z₂ / (1 + z r)) + (deriv z r / (1 + z r)) ^ 2 by ring]
    have hsquare : (deriv z r / (1 + z r)) ^ 2 ≤ E := by
      rw [← sq_abs]
      calc
        |deriv z r / (1 + z r)| ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsmall 2
        _ ≤ E := by nlinarith only [mul_nonneg hnonneg (sub_nonneg.mpr hE)]
    calc
      _ ≤ |-(z₂ / (1 + z r))| + |(deriv z r / (1 + z r)) ^ 2| := abs_add_le _ _
      _ ≤ 2 * E := by
        rw [abs_neg, abs_of_nonneg (sq_nonneg (deriv z r / (1 + z r)))]
        linarith [(hdiv z₂).trans h₂]


private theorem hasDerivAt_cutoff_eq_const {f : ℝ → ℝ} {a x v : ℝ}
    (hf : DifferentiableAt ℝ f x) (heq : ∀ y ≥ a, f y = v) (hx : a ≤ x) :
    HasDerivAt f 0 x := by
  have h := (hasDerivAt_const x v).hasDerivWithinAt (s := Ici a)
  have h' := h.congr (fun y hy => heq y hy) (heq x hx)
  have hu := uniqueDiffOn_Ici a x hx
  have hzero := (hf.hasDerivAt.hasDerivWithinAt.derivWithin hu).symm.trans (h'.derivWithin hu)
  exact hf.hasDerivAt.congr_deriv hzero

/-- The first radial derivative of the cutoff term follows by the product and chain rules. -/
theorem hasDerivAt_radial_weight_cutoff {p ε r a : ℝ} {ψ ξ : ℝ → ℝ}
    (hξ : HasDerivAt ξ a r) (hψ : DifferentiableAt ℝ ψ (ξ r)) :
    HasDerivAt (radialWeightCutoff p ε ψ ξ)
      (p * Real.exp ((2 - 2 * ε ^ 3) * ξ r) *
        (deriv ψ (ξ r) + (2 - 2 * ε ^ 3) * ψ (ξ r)) * a) r := by
  have hexp := (hξ.const_mul (2 - 2 * ε ^ 3)).exp
  have h := ((hψ.hasDerivAt.comp r hξ).mul hexp).const_mul p
  exact h.congr_deriv (by simp only [Function.comp_apply]; ring)

/-- The second radial derivative of the scalar cutoff term. -/
theorem hasDerivAt_deriv_radial_weight_cutoff {p ε r a₁ : ℝ} {ψ ξ A : ℝ → ℝ}
    (hξ : ∀ s, HasDerivAt ξ (A s) s) (hA : HasDerivAt A a₁ r)
    (hψ : Differentiable ℝ ψ) (hψ₂ : DifferentiableAt ℝ (deriv ψ) (ξ r)) :
    HasDerivAt (deriv (radialWeightCutoff p ε ψ ξ))
      (p * Real.exp ((2 - 2 * ε ^ 3) * ξ r) *
        ((deriv (deriv ψ) (ξ r) + 2 * (2 - 2 * ε ^ 3) * deriv ψ (ξ r) +
          (2 - 2 * ε ^ 3) ^ 2 * ψ (ξ r)) * (A r) ^ 2 +
          (deriv ψ (ξ r) + (2 - 2 * ε ^ 3) * ψ (ξ r)) * a₁)) r := by
  let k := 2 - 2 * ε ^ 3
  have hexp := ((hξ r).const_mul k).exp.const_mul p
  have hpoly := (hψ₂.hasDerivAt.comp r (hξ r)).add
    (((hψ (ξ r)).hasDerivAt.comp r (hξ r)).const_mul k)
  have h := ((hexp.mul hpoly).mul hA).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s =>
      (hasDerivAt_radial_weight_cutoff (p := p) (ε := ε) (hξ s) (hψ (ξ s))).deriv)
  exact h.congr_deriv (by simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, k]; ring)

private theorem radial_weight_cutoff_nonneg {p ε : ℝ} {ψ ξ : ℝ → ℝ}
    (hp : 0 ≤ p) (hψ : ∀ x, 0 ≤ ψ x) (r : ℝ) :
    0 ≤ radialWeightCutoff p ε ψ ξ r :=
  mul_nonneg hp (mul_nonneg (hψ _) (Real.exp_pos _).le)

/-- The actual logarithmic slope on the closed tail where the scalar cutoff equals one. -/
theorem radial_weight_gamma_tail_eq {c rc ε p r a : ℝ} {ψ ξ γ₀ : ℝ → ℝ}
    (hc : 0 < c) (hp : 0 ≤ p) (hr : 2 ≤ ξ r) (hξ : HasDerivAt ξ a r)
    (hψ : DifferentiableAt ℝ ψ (ξ r)) (hψone : ∀ x ≥ 2, ψ x = 1)
    (hγ₀ : Continuous γ₀) (hg : γ₀ r = (2 - ε ^ 3) * a + ε ^ 5) :
    radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀ r =
      ε ^ 5 + a * (2 - ε ^ 3 - (2 - 2 * ε ^ 3) *
        (1 - radialWeightRho (radialWeightCutoff p ε ψ ξ) r)) := by
  have hψ' := (hasDerivAt_cutoff_eq_const hψ hψone hr).deriv
  have hz : 0 ≤ radialWeightCutoff p ε ψ ξ r := by
    unfold radialWeightCutoff
    rw [hψone _ hr, one_mul]
    exact mul_nonneg hp (Real.exp_pos _).le
  rw [radial_weight_gamma_eq hc hz (hasDerivAt_radial_weight_cutoff hξ hψ) hγ₀,
    hg, hψ', hψone _ hr]
  have hden : 0 < 1 + radialWeightCutoff p ε ψ ξ r := by linarith
  have heq : radialWeightCutoff p ε ψ ξ r =
      p * Real.exp ((2 - 2 * ε ^ 3) * ξ r) := by simp only [radialWeightCutoff, hψone _ hr, one_mul]
  rw [radialWeightRho, ← heq]
  field_simp [hden.ne']
  ring

private theorem radial_weight_tail_scalar_bounds {ε B a ρ : ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hB : 2 - ε ^ 3 / 4 ≤ 2 * B)
    (ha : a ∈ Icc (0 : ℝ) 1) (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    ε ^ 5 ≤ ε ^ 5 + a * (2 - ε ^ 3 - (2 - 2 * ε ^ 3) * (1 - ρ)) ∧
    ε ^ 5 + a * (2 - ε ^ 3 - (2 - 2 * ε ^ 3) * (1 - ρ)) ≤ 2 * B - ε ^ 3 / 2 := by
  have hε3 : ε ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hε.le hεmax 3
  have hε2 : ε ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hεmax 2
  have hε5 : ε ^ 5 ≤ ε ^ 3 / 4 := by
    nlinarith only [mul_nonneg (pow_nonneg hε.le 3) (sub_nonneg.mpr hε2)]
  have hk : 0 ≤ 2 - 2 * ε ^ 3 := by linarith
  have hlow : 0 ≤ 2 - ε ^ 3 - (2 - 2 * ε ^ 3) * (1 - ρ) := by
    nlinarith only [mul_nonneg hk hρ.1, pow_nonneg hε.le 3]
  have hhigh : 2 - ε ^ 3 - (2 - 2 * ε ^ 3) * (1 - ρ) ≤ 2 - ε ^ 3 := by
    linarith only [mul_nonneg hk (sub_nonneg.mpr hρ.2)]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg ha.1 hlow)
  · have := mul_le_mul_of_nonneg_right ha.2 hlow
    linarith only [this, hhigh, hε5, hB]

private theorem radial_weight_rho_mem_Icc {z : ℝ → ℝ} {r : ℝ} (hz : 0 ≤ z r) :
    radialWeightRho z r ∈ Icc (0 : ℝ) 1 := by
  have h : 1 ≤ 1 + z r := by linarith
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ h⟩

/-- On the tail the actual logarithmic slope lies between `ε^5` and `2*B-ε^3/2`. -/
theorem radial_weight_gamma_tail_bounds {c rc ε B p r a : ℝ} {ψ ξ γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hB : 2 - ε ^ 3 / 4 ≤ 2 * B)
    (hc : 0 < c) (hp : 0 ≤ p) (hr : 2 ≤ ξ r) (hξ : HasDerivAt ξ a r)
    (ha : a ∈ Icc (0 : ℝ) 1) (hψ : DifferentiableAt ℝ ψ (ξ r))
    (hψone : ∀ x ≥ 2, ψ x = 1) (hγ₀ : Continuous γ₀)
    (hg : γ₀ r = (2 - ε ^ 3) * a + ε ^ 5) :
    radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀ r ∈
      Icc (ε ^ 5) (2 * B - ε ^ 3 / 2) := by
  rw [radial_weight_gamma_tail_eq hc hp hr hξ hψ hψone hγ₀ hg]
  refine radial_weight_tail_scalar_bounds hε hεmax hB ha (radial_weight_rho_mem_Icc ?_)
  unfold radialWeightCutoff
  rw [hψone _ hr, one_mul]
  exact mul_nonneg hp (Real.exp_pos _).le


/-- The actual tail slope is nonincreasing wherever the radius increases and
the coefficient `A` is nonnegative and nonincreasing. -/
theorem radial_weight_gamma_tail_antitoneOn {c rc ε p : ℝ} {ψ ξ A γ₀ : ℝ → ℝ}
    {S : Set ℝ} (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hc : 0 < c) (hp : 0 ≤ p)
    (hS : ∀ r ∈ S, 2 ≤ ξ r) (hξ : ∀ r ∈ S, HasDerivAt ξ (A r) r)
    (hξmono : MonotoneOn ξ S) (hA : ∀ r ∈ S, 0 ≤ A r) (hAmono : AntitoneOn A S)
    (hψ : Differentiable ℝ ψ) (hψone : ∀ x ≥ 2, ψ x = 1)
    (hγ₀ : Continuous γ₀) (hg : ∀ r ∈ S, γ₀ r = (2 - ε ^ 3) * A r + ε ^ 5) :
    AntitoneOn (radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀) S := by
  let k := 2 - 2 * ε ^ 3
  have hk : 0 ≤ k := by
    have := pow_le_pow_left₀ hε.le hεmax 3
    dsimp [k]
    linarith
  intro x hx y hy hxy
  rw [radial_weight_gamma_tail_eq hc hp (hS y hy) (hξ y hy) (hψ _) hψone hγ₀ (hg y hy),
    radial_weight_gamma_tail_eq hc hp (hS x hx) (hξ x hx) (hψ _) hψone hγ₀ (hg x hx)]
  have hρ (r : ℝ) (hr : r ∈ S) :
      radialWeightRho (radialWeightCutoff p ε ψ ξ) r = (1 + p * Real.exp (k * ξ r))⁻¹ := by
    simp only [radialWeightRho, radialWeightCutoff, hψone _ (hS r hr), one_mul, k]
  rw [hρ x hx, hρ y hy]
  let R (r : ℝ) := (1 + p * Real.exp (k * ξ r))⁻¹
  have hden (r : ℝ) : 0 < 1 + p * Real.exp (k * ξ r) := by
    linarith [mul_nonneg hp (Real.exp_pos (k * ξ r)).le]
  have hR : R y ≤ R x :=
    (inv_le_inv₀ (hden y) (hden x)).mpr
      (add_le_add_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hξmono hx hy hxy) hk)) hp) _)
  have hbr : 0 ≤ ε ^ 3 + k * R y :=
    add_nonneg (pow_nonneg hε.le _) (mul_nonneg hk (inv_nonneg.mpr (hden y).le))
  have hm := mul_le_mul (hAmono hx hy hxy)
    (add_le_add_right (mul_le_mul_of_nonneg_left hR hk) _) hbr (hA x hx)
  exact add_le_add_right (by
    change A y * (2 - ε ^ 3 - k * (1 - R y)) ≤ A x * (2 - ε ^ 3 - k * (1 - R x))
    have heq (r : ℝ) : 2 - ε ^ 3 - k * (1 - R r) = ε ^ 3 + k * R r := by
      dsimp [k]; ring
    simpa only [heq] using hm) _

/-- On the closed tail the radial derivative of the actual slope is nonpositive. -/
theorem deriv_radial_weight_gamma_tail_nonpos {c rc ε p r a₁ : ℝ} {ψ ξ A γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hc : 0 < c) (hp : 0 ≤ p) (hr : 2 ≤ ξ r)
    (hξ : ∀ s, HasDerivAt ξ (A s) s) (hA : HasDerivAt A a₁ r) (ha₁ : a₁ ≤ 0)
    (hψ : Differentiable ℝ ψ) (hψ₂ : DifferentiableAt ℝ (deriv ψ) (ξ r))
    (hψnonneg : ∀ x, 0 ≤ ψ x) (hψone : ∀ x ≥ 2, ψ x = 1)
    (hγ₀ : Continuous γ₀) (hg : ∀ s, 1 / 2 ≤ ξ s → γ₀ s = (2 - ε ^ 3) * A s + ε ^ 5) :
    deriv (radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀) r ≤ 0 := by
  let z := radialWeightCutoff p ε ψ ξ
  let k := 2 - 2 * ε ^ 3
  have hk : 0 ≤ k := by
    have := pow_le_pow_left₀ hε.le hεmax 3
    dsimp [k]
    linarith
  have hz : ∀ s, 0 ≤ z s := radial_weight_cutoff_nonneg hp hψnonneg
  have hden : 0 < 1 + z r := by linarith [hz r]
  have hzexp : z r = p * Real.exp (k * ξ r) := by
    simp only [z, radialWeightCutoff, k, hψone _ hr, one_mul]
  have hψ' (x : ℝ) (hx : 2 ≤ x) : deriv ψ x = 0 :=
    (hasDerivAt_cutoff_eq_const (hψ x) hψone hx).deriv
  have hψ'' := (hasDerivAt_cutoff_eq_const hψ₂ hψ' hr).deriv
  have hz₁ : deriv z r = z r * k * A r := by
    rw [(hasDerivAt_radial_weight_cutoff (hξ r) (hψ (ξ r))).deriv,
      hψ' _ hr, hψone _ hr, mul_one, zero_add, hzexp]
  have hz₂ : HasDerivAt (deriv z)
      (z r * (k ^ 2 * (A r) ^ 2 + k * a₁)) r := by
    refine (hasDerivAt_deriv_radial_weight_cutoff hξ hA hψ hψ₂).congr_deriv ?_
    simp only [hψ'' , hψ' _ hr, hψone _ hr, mul_zero, add_zero, zero_add, mul_one, hzexp, k]
  have hg₁ : HasDerivAt γ₀ ((2 - ε ^ 3) * a₁) r := by
    refine ((hA.const_mul (2 - ε ^ 3)).add_const (ε ^ 5)).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ s in nhds r, (1 / 2 : ℝ) < ξ s :=
      (hξ r).continuousAt.eventually (lt_mem_nhds (by linarith : (1 / 2 : ℝ) < ξ r))
    exact hnear.mono fun s hs => hg s hs.le
  change deriv (radialWeightGamma c rc z γ₀) r ≤ 0
  rw [(hasDerivAt_radial_weight_gamma hc hz
    (fun s => (hasDerivAt_radial_weight_cutoff (hξ s) (hψ (ξ s))).differentiableAt)
    hz₂ hγ₀ hg₁).deriv, hz₁]
  have heq :
      (2 - ε ^ 3) * a₁ - z r * (k ^ 2 * (A r) ^ 2 + k * a₁) / (1 + z r) +
        (z r * k * A r / (1 + z r)) ^ 2 =
      a₁ * (ε ^ 3 + k / (1 + z r)) - (k * A r) ^ 2 * z r / (1 + z r) ^ 2 := by
    field_simp [hden.ne']
    dsimp [k]
    ring
  rw [heq]
  exact sub_nonpos_of_le (le_trans
    (mul_nonpos_of_nonpos_of_nonneg ha₁
      (add_nonneg (pow_nonneg hε.le _) (div_nonneg hk hden.le)))
    (div_nonneg (mul_nonneg (sq_nonneg _) (hz r)) (sq_nonneg _)))

/-- The scalar potential on the tail has the explicit lower bound `ε^8/4`. -/
theorem radial_weight_tail_potential {ε B γ γr Q : ℝ}
    (hε : 0 ≤ ε) (hγ : γ ∈ Icc (ε ^ 5) (2 * B - ε ^ 3 / 2))
    (hγr : γr ≤ 0) (hQ : 0 ≤ Q) :
    ε ^ 8 / 4 ≤ B * γ - γ ^ 2 / 2 - γr / 2 + Q := by
  have h := radial_weight_potential_lower (pow_nonneg hε 5)
    (div_nonneg (pow_nonneg hε 3) (by norm_num : (0 : ℝ) ≤ 2))
    hγ.1 (by linarith only [hγ.2] : ε ^ 3 / 2 ≤ 2 * B - γ) hγr hQ
  convert h using 1
  ring


/-- On the transition region the slope and its derivative differ from the reference
by at most `12 * exp 4 * M^2 * p` and twice that amount, respectively.
Here `M` bounds one, the two cutoff derivatives, and the radial derivative of `A`. -/
theorem radial_weight_gamma_transition_perturbation
    {c rc ε p r M g₁ : ℝ} {ψ ξ A γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hc : 0 < c) (hp : 0 ≤ p)
    (hr : ξ r ∈ Icc (1 : ℝ) 2)
    (hξ : ∀ s, HasDerivAt ξ (A s) s) (ha : A r ∈ Icc (0 : ℝ) 1)
    (hψ : Differentiable ℝ ψ) (hψ₂ : DifferentiableAt ℝ (deriv ψ) (ξ r))
    (hψrange : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (hA : DifferentiableAt ℝ A r) (hM : 1 ≤ M) (hAM : |deriv A r| ≤ M)
    (hψM : |deriv ψ (ξ r)| ≤ M) (hψ₂M : |deriv (deriv ψ) (ξ r)| ≤ M)
    (hγ₀ : Continuous γ₀) (hg₁ : HasDerivAt γ₀ g₁ r)
    (hsmall : 12 * Real.exp 4 * M ^ 2 * p ≤ 1) :
    |radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀ r - γ₀ r| ≤
      12 * Real.exp 4 * M ^ 2 * p ∧
    |deriv (radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀) r - g₁| ≤
      2 * (12 * Real.exp 4 * M ^ 2 * p) := by
  let z := radialWeightCutoff p ε ψ ξ
  let k := 2 - 2 * ε ^ 3
  have hk₀ : 0 ≤ k := by
    have := pow_le_pow_left₀ hε.le hεmax 3
    dsimp [k]
    linarith
  have hk₂ : k ≤ 2 := by dsimp [k]; linarith [pow_nonneg hε.le 3]
  have hM₀ : 0 ≤ M := by linarith
  have hM₂ : M ≤ M ^ 2 := by nlinarith only [mul_nonneg hM₀ (sub_nonneg.mpr hM)]
  have hP : |ψ (ξ r)| ≤ 1 := by
    rw [abs_of_nonneg (hψrange _).1]
    exact (hψrange _).2
  have hAa : |A r| ≤ 1 := by simpa only [abs_of_nonneg ha.1] using ha.2
  have hAa₂ : |(A r) ^ 2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [one_pow] using pow_le_pow_left₀ ha.1 ha.2 2
  have hexp : Real.exp (k * ξ r) ≤ Real.exp 4 := by
    apply Real.exp_le_exp.mpr
    calc
      k * ξ r ≤ 2 * 2 :=
        mul_le_mul hk₂ hr.2 (by linarith only [hr.1]) (by norm_num)
      _ = 4 := by norm_num
  let U := deriv ψ (ξ r) + k * ψ (ξ r)
  let V := deriv (deriv ψ) (ξ r) + 2 * k * deriv ψ (ξ r) + k ^ 2 * ψ (ξ r)
  have hU : |U| ≤ 3 * M := by
    have hkP := mul_le_mul hk₂ hP (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    calc
      |U| ≤ |deriv ψ (ξ r)| + |k * ψ (ξ r)| := abs_add_le _ _
      _ ≤ 3 * M := by rw [abs_mul, abs_of_nonneg hk₀]; linarith only [hψM, hkP, hM]
  have hV : |V| ≤ 9 * M := by
    have hkψ := mul_le_mul (show 2 * k ≤ 4 by linarith only [hk₂]) hψM
      (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
    have hk₂P := mul_le_mul (pow_le_pow_left₀ hk₀ hk₂ 2) hP
      (abs_nonneg _) (sq_nonneg (2 : ℝ))
    calc
      |V| ≤ |deriv (deriv ψ) (ξ r)| + |2 * k * deriv ψ (ξ r)| + |k ^ 2 * ψ (ξ r)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ ≤ 9 * M := by
        rw [abs_mul (2 * k), abs_mul (k ^ 2), abs_of_nonneg (mul_nonneg (by norm_num) hk₀),
          abs_of_nonneg (sq_nonneg k)]
        linarith only [hψ₂M, hkψ, hk₂P, hM]
  have hcoef : |p * Real.exp (k * ξ r)| ≤ p * Real.exp 4 := by
    rw [abs_of_nonneg (mul_nonneg hp (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left hexp hp
  have hcoef₀ := mul_nonneg hp (Real.exp_pos (4 : ℝ)).le
  let z₂ := p * Real.exp (k * ξ r) * (V * (A r) ^ 2 + U * deriv A r)
  have hz₂ : HasDerivAt (deriv z) z₂ r :=
    hasDerivAt_deriv_radial_weight_cutoff hξ hA.hasDerivAt hψ hψ₂
  have hz₁ : |deriv z r| ≤ 12 * Real.exp 4 * M ^ 2 * p := by
    rw [(hasDerivAt_radial_weight_cutoff (p := p) (ε := ε) (hξ r) (hψ _)).deriv]
    change |p * Real.exp (k * ξ r) * U * A r| ≤ _
    rw [abs_mul, abs_mul]
    calc
      _ ≤ p * Real.exp 4 * (3 * M) * 1 :=
        mul_le_mul (mul_le_mul hcoef hU (abs_nonneg _) hcoef₀)
          hAa (abs_nonneg _) (mul_nonneg hcoef₀ (by linarith))
      _ ≤ 12 * Real.exp 4 * M ^ 2 * p := by
        nlinarith only [mul_nonneg hcoef₀ (sub_nonneg.mpr (show 3 * M ≤ 12 * M ^ 2 by linarith))]
  have hz₂bound : |z₂| ≤ 12 * Real.exp 4 * M ^ 2 * p := by
    have hsum : |V * (A r) ^ 2 + U * deriv A r| ≤ 12 * M ^ 2 := by
      calc
        _ ≤ |V * (A r) ^ 2| + |U * deriv A r| := abs_add_le _ _
        _ ≤ 9 * M * 1 + 3 * M * M := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hV hAa₂ (abs_nonneg _) (by linarith))
            (mul_le_mul hU hAM (abs_nonneg _) (by linarith))
        _ ≤ 12 * M ^ 2 := by nlinarith only [hM₂]
    change |p * Real.exp (k * ξ r) * (V * (A r) ^ 2 + U * deriv A r)| ≤ _
    rw [abs_mul]
    calc
      _ ≤ p * Real.exp 4 * (12 * M ^ 2) := mul_le_mul hcoef hsum (abs_nonneg _) hcoef₀
      _ = _ := by ring
  exact radial_weight_gamma_perturbation hc
    (radial_weight_cutoff_nonneg hp fun x => (hψrange x).1)
    (fun s => (hasDerivAt_radial_weight_cutoff (hξ s) (hψ _)).differentiableAt)
    hz₂ hγ₀ hg₁ hsmall hz₁ hz₂bound

/-- A transition perturbation of size `E ≤ ε^8/32` preserves positivity.
The slope keeps a gap of `ε^3/4` from `2*B`, and the potential is at least `ε^8/32`. -/
theorem radial_weight_transition_positive {ε B γ γr γ₀ γ₀r Q E : ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hγ₀ : γ₀ ∈ Icc (ε ^ 5) (2 * B - ε ^ 3 / 2))
    (hγ₀r : γ₀r ≤ 0) (hQ : 0 ≤ Q) (hE : E ≤ ε ^ 8 / 32)
    (hγ : |γ - γ₀| ≤ E) (hγr : |γr - γ₀r| ≤ 2 * E) :
    γ ∈ Icc (ε ^ 5 / 2) (2 * B - ε ^ 3 / 4) ∧
      ε ^ 8 / 32 ≤ B * γ - γ ^ 2 / 2 - γr / 2 + Q := by
  have hε3 : ε ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hε.le (show ε ≤ 1 by linarith) 3
  have hε5 : ε ^ 5 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hε.le (show ε ≤ 1 by linarith) 5
  have hE₅ : E ≤ ε ^ 5 / 2 := by
    nlinarith only [hE, pow_nonneg hε.le 5,
      mul_nonneg (pow_nonneg hε.le 5) (sub_nonneg.mpr hε3)]
  have hE₃ : E ≤ ε ^ 3 / 4 := by
    nlinarith only [hE, pow_nonneg hε.le 3,
      mul_nonneg (pow_nonneg hε.le 3) (sub_nonneg.mpr hε5)]
  have hlow : ε ^ 5 / 2 ≤ γ := by linarith only [(abs_le.mp hγ).1, hγ₀.1, hE₅]
  have hgap : ε ^ 3 / 4 ≤ 2 * B - γ := by linarith only [(abs_le.mp hγ).2, hγ₀.2, hE₃]
  have hderiv : γr ≤ 2 * E := by linarith only [(abs_le.mp hγr).2, hγ₀r]
  refine ⟨⟨hlow, by linarith only [hgap]⟩, ?_⟩
  have h := radial_weight_potential_lower
    (div_nonneg (pow_nonneg hε.le 5) (by norm_num : (0 : ℝ) ≤ 2))
    (div_nonneg (pow_nonneg hε.le 3) (by norm_num : (0 : ℝ) ≤ 4)) hlow hgap hderiv hQ
  nlinarith only [h, hE]

/-- The background contribution to the potential is nonnegative for `A ≤ 1` and `α ≤ 3/2`. In (5.3)
it is `Q_b`, with `s = sinh ρ`. -/
theorem radial_weight_background_potential_nonneg {A α s : ℝ}
    (hA : A ≤ 1) (hα : α ≤ 3 / 2) :
    0 ≤ (1 - A) / s ^ 2 + α ^ 2 * (3 - 2 * α) :=
  add_nonneg (div_nonneg (sub_nonneg.mpr hA) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (by linarith))

/-- The tail estimate for the actual multiplier and the background potential in Section 5.2, (5.23).
The scalar `s` stands for `sinh (ξ r)`. -/
theorem radial_weight_tail_positive
    {c rc ε B p r a₁ α s : ℝ} {ψ ξ A γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hB : 2 - ε ^ 3 / 4 ≤ 2 * B)
    (hc : 0 < c) (hp : 0 ≤ p) (hr : 2 ≤ ξ r)
    (hξ : ∀ u, HasDerivAt ξ (A u) u) (hA : HasDerivAt A a₁ r)
    (ha : A r ∈ Icc (0 : ℝ) 1) (ha₁ : a₁ ≤ 0) (hα : α ≤ 3 / 2)
    (hψ : Differentiable ℝ ψ) (hψ₂ : DifferentiableAt ℝ (deriv ψ) (ξ r))
    (hψnonneg : ∀ x, 0 ≤ ψ x) (hψone : ∀ x ≥ 2, ψ x = 1)
    (hγ₀ : Continuous γ₀) (hg : ∀ u, 1 / 2 ≤ ξ u → γ₀ u = (2 - ε ^ 3) * A u + ε ^ 5) :
    let γ := radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀
    γ r ∈ Icc (ε ^ 5) (2 * B - ε ^ 3 / 2) ∧
      ε ^ 8 / 4 ≤ B * γ r - (γ r) ^ 2 / 2 - deriv γ r / 2 +
        ((1 - A r) / s ^ 2 + α ^ 2 * (3 - 2 * α)) := by
  have hb := radial_weight_gamma_tail_bounds (rc := rc) hε hεmax hB hc hp hr (hξ r) ha
    (hψ (ξ r)) hψone hγ₀ (hg r (by linarith only [hr]))
  have hd := deriv_radial_weight_gamma_tail_nonpos (rc := rc) hε hεmax hc hp hr hξ hA ha₁
    hψ hψ₂ hψnonneg hψone hγ₀ hg
  exact ⟨hb, radial_weight_tail_potential hε.le hb hd
    (radial_weight_background_potential_nonneg ha.2 hα)⟩

/-- The transition perturbation gives a small upper bound on the slope derivative
when the reference slope is nonincreasing, and a positive lower bound on the potential. -/
theorem radial_weight_transition_estimates
    {c rc ε B p r M g₁ Q : ℝ} {ψ ξ A γ₀ : ℝ → ℝ}
    (hε : 0 < ε) (hεmax : ε ≤ 1 / 2) (hB : 2 - ε ^ 3 / 4 ≤ 2 * B)
    (hc : 0 < c) (hp : 0 ≤ p) (hr : ξ r ∈ Icc (1 : ℝ) 2)
    (hξ : ∀ u, HasDerivAt ξ (A u) u) (ha : A r ∈ Icc (0 : ℝ) 1)
    (hψ : Differentiable ℝ ψ) (hψ₂ : DifferentiableAt ℝ (deriv ψ) (ξ r))
    (hψrange : ∀ x, ψ x ∈ Icc (0 : ℝ) 1)
    (hA : DifferentiableAt ℝ A r) (hM : 1 ≤ M) (hAM : |deriv A r| ≤ M)
    (hψM : |deriv ψ (ξ r)| ≤ M) (hψ₂M : |deriv (deriv ψ) (ξ r)| ≤ M)
    (hγ₀ : Continuous γ₀) (hg : γ₀ r = (2 - ε ^ 3) * A r + ε ^ 5)
    (hg₁ : HasDerivAt γ₀ g₁ r) (hg₁nonpos : g₁ ≤ 0) (hQ : 0 ≤ Q)
    (hsmall : 12 * Real.exp 4 * M ^ 2 * p ≤ ε ^ 8 / 32) :
    let γ := radialWeightGamma c rc (radialWeightCutoff p ε ψ ξ) γ₀
    γ r ∈ Icc (ε ^ 5 / 2) (2 * B - ε ^ 3 / 4) ∧
      deriv γ r ≤ 2 * (12 * Real.exp 4 * M ^ 2 * p) ∧
      ε ^ 8 / 32 ≤ B * γ r - (γ r) ^ 2 / 2 - deriv γ r / 2 + Q := by
  have hε8 : ε ^ 8 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hε.le (show ε ≤ 1 by linarith) 8
  obtain ⟨hγ, hd⟩ := radial_weight_gamma_transition_perturbation (rc := rc) hε hεmax hc hp hr hξ ha
    hψ hψ₂ hψrange hA hM hAM hψM hψ₂M hγ₀ hg₁ (by linarith only [hsmall, hε8])
  have hb : γ₀ r ∈ Icc (ε ^ 5) (2 * B - ε ^ 3 / 2) := by
    rw [hg]
    simpa only [mem_Icc, sub_self, mul_zero, sub_zero, add_comm (ε ^ 5) _, mul_comm (A r) _] using
      radial_weight_tail_scalar_bounds hε hεmax hB ha
        (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  obtain ⟨hsl, hpot⟩ := radial_weight_transition_positive hε hεmax hb hg₁nonpos hQ hsmall hγ hd
  exact ⟨hsl, by linarith only [(abs_le.mp hd).2, hg₁nonpos], hpot⟩

end NLW
