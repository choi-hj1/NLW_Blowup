module

public import NLW.Radial.OuterCoercivity
public import NLW.Radial.PrincipalDerivative
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import NLW.Radial.RatioExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The extended radial coefficients of the outer operator -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The principal coefficient in the physical scaled coordinate. -/
@[expose] noncomputable def outerPrincipal (α L : ℝ) (v : ℝ → ℝ) (κ : ℝ) : ℝ :=
  radialP α κ (radialRatio α L v (radialXi α L κ))

/-- The angular coefficient, after cancellation of the principal coefficient and
conversion from hyperbolic radius to scaled radius. -/
@[expose] noncomputable def outerAngular (α L κ : ℝ) : ℝ :=
  (1 - α * L) ^ 2 / (1 - α * L * κ) ^ 2

/-- The scaled potential, with the inverse hyperbolic sine squared written in
terms of the scaled radius. -/
@[expose] noncomputable def outerPotential (ε α L : ℝ) (v : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (ε ^ 2 / 4) *
    ((4 * (α * L) * (κ - outerPrincipal α L v κ) / (1 - α * L * κ) ^ 2 +
      α ^ 2 * (3 - 2 * α)) / outerPrincipal α L v κ)

/-- The fixed smooth cutoff from a quarter to a half in the scaled coordinate. -/
@[expose] noncomputable def outerCoefficientCutoff (κ : ℝ) : ℝ :=
  Real.smoothTransition (4 * κ - 1)

/-- Smooth interpolation from a constant to a physical coefficient. -/
@[expose] noncomputable def outerBlend (a : ℝ) (f : ℝ → ℝ) (κ : ℝ) : ℝ :=
  a + outerCoefficientCutoff κ * (f κ - a)

/-- The coefficient functions of (5.3) in the multiplier coordinate `κ = 1 + ε * x`, with constant
values at the artificial end. -/
@[expose] noncomputable def radialOuterCoefficients (ε ℓ α : ℝ) (v : ℝ → ℝ) :
    OuterCoefficients where
  eps := ε
  lam := ε ^ (3 / 64 : ℝ)
  K := radialCut ε
  k := Real.sqrt (1 + 2 * α)
  B := radialConjugationB α
  xc := (radialCut ε - 1) / ε
  P x := outerBlend (ε ^ 2) (outerPrincipal α (ε ^ 2 * ℓ) v) (1 + ε * x)
  b x := outerBlend 1 (outerAngular α (ε ^ 2 * ℓ)) (1 + ε * x)
  q x := outerBlend 0 (outerPotential ε α (ε ^ 2 * ℓ) v) (1 + ε * x)

private theorem outerBlend_eq_const {a κ : ℝ} {f : ℝ → ℝ} (h : κ ≤ 1 / 4) :
    outerBlend a f κ = a := by
  have hz : outerCoefficientCutoff κ = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith only [h])
  simp only [outerBlend, hz, zero_mul, add_zero]

private theorem outerBlend_eq_physical {a κ : ℝ} {f : ℝ → ℝ} (h : 1 / 2 ≤ κ) :
    outerBlend a f κ = f κ := by
  have ho : outerCoefficientCutoff κ = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [h])
  simp only [outerBlend, ho, one_mul, add_sub_cancel]

/-- All three coefficients equal their artificial-end constants at and below
the quarter-scale threshold. -/
theorem radialOuterCoefficients_eq_const {ε ℓ α x : ℝ} {v : ℝ → ℝ}
    (hx : 1 + ε * x ≤ 1 / 4) :
    let c := radialOuterCoefficients ε ℓ α v
    c.P x = ε ^ 2 ∧ c.b x = 1 ∧ c.q x = 0 :=
  ⟨outerBlend_eq_const hx, outerBlend_eq_const hx, outerBlend_eq_const hx⟩

/-- All three coefficients equal their physical formulas at and above the
half-scale threshold. -/
theorem radialOuterCoefficients_eq_physical {ε ℓ α x : ℝ} {v : ℝ → ℝ}
    (hx : 1 / 2 ≤ 1 + ε * x) :
    let c := radialOuterCoefficients ε ℓ α v
    c.P x = outerPrincipal α (ε ^ 2 * ℓ) v (1 + ε * x) ∧
    c.b x = outerAngular α (ε ^ 2 * ℓ) (1 + ε * x) ∧
    c.q x = outerPotential ε α (ε ^ 2 * ℓ) v (1 + ε * x) :=
  ⟨outerBlend_eq_physical hx, outerBlend_eq_physical hx, outerBlend_eq_physical hx⟩

private theorem inv_sinh_sq_radialXi {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) :
    1 / Real.sinh (radialXi α L κ) ^ 2 = 4 * (α * L * κ) / (1 - α * L * κ) ^ 2 := by
  let ξ := radialXi α L κ
  have he : Real.exp (-2 * ξ) = α * L * κ := by
    rw [← mul_radial_kappa_eq_exp hα.ne' hL.ne', radialKappa_radialXi hα hL hκ]
  have he' : Real.exp (-ξ) ^ 2 = α * L * κ := by
    rw [← he, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hu : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hs : Real.sinh ξ * Real.exp (-ξ) = (1 - α * L * κ) / 2 := by
    rw [Real.sinh_eq, sub_div, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, hu,
      ← pow_two, he']
    ring
  change 1 / Real.sinh ξ ^ 2 = _
  rw [← mul_div_mul_right _ _ (pow_ne_zero 2 (Real.exp_ne_zero (-ξ))), ← mul_pow, hs, he', div_pow, div_div_eq_mul_div]
  ring

/-- On the positive physical interval the principal coefficient is exactly
`κ A_b`. -/
theorem outerPrincipal_eq_mul_radialA {α L κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (hv : 0 < v (radialXi α L κ)) (hv' : v (radialXi α L κ) < 1) :
    outerPrincipal α L v κ = κ * radialA α (v (radialXi α L κ)) := by
  let R := radialRatio α L v (radialXi α L κ)
  have hR : 0 < R := radial_ratio_pos hα hL hv'
  have hRmul : α * κ * R = 1 - v (radialXi α L κ) := by
    dsimp only [R, radialRatio]
    rw [radialKappa_radialXi hα hL hκ, mul_div_cancel₀ _ (mul_ne_zero hα.ne' hκ.ne')]
  exact radialP_eq_mul_coefficient hα hκ hR (by linarith only [hRmul, hv])
    (by linarith only [hRmul])

/-- The angular formula is the physical ratio `C_b J² / P_b`. -/
theorem outerAngular_eq_radial_ratio {α L κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (hξ : 0 < radialXi α L κ) (hξ₁ : 0 < radialXi α L 1)
    (hA : outerPrincipal α L v κ = κ * radialA α (v (radialXi α L κ)))
    (hP : outerPrincipal α L v κ ≠ 0) :
    outerAngular α L κ =
      (radialA α (v (radialXi α L κ)) / Real.sinh (radialXi α L κ) ^ 2) *
        Real.sinh (radialXi α L 1) ^ 2 / outerPrincipal α L v κ := by
  have hd : 0 < 1 - α * L * κ := by
    rw [sub_pos, ← radialKappa_radialXi hα hL hκ]
    exact mul_radial_kappa_lt_one hα hL hξ
  have hd₁ : 0 < 1 - α * L := by
    have h := mul_radial_kappa_lt_one hα hL hξ₁
    rw [radialKappa_radialXi hα hL zero_lt_one, mul_one] at h
    exact sub_pos.mpr h
  have hS₁ := inv_sinh_sq_radialXi hα hL (κ := 1) zero_lt_one
  rw [mul_one] at hS₁
  have hJ : Real.sinh (radialXi α L 1) ^ 2 = (1 - α * L) ^ 2 / (4 * (α * L)) := by
    have h := congrArg Inv.inv hS₁
    simpa only [one_div, inv_inv, inv_div] using h
  have hAn : radialA α (v (radialXi α L κ)) ≠ 0 := by
    intro hz
    exact hP (by rw [hA, hz, mul_zero])
  rw [div_eq_mul_one_div (radialA α (v (radialXi α L κ))), inv_sinh_sq_radialXi hα hL hκ, hJ, hA, outerAngular]
  field_simp [hd.ne', hd₁.ne', hAn]

/-- The potential formula is the physical ratio `ε² Q_b / (4 P_b)`. -/
theorem outerPotential_eq_radial_ratio {ε α L κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) (hξ : 0 < radialXi α L κ)
    (hA : outerPrincipal α L v κ = κ * radialA α (v (radialXi α L κ)))
    (hP : outerPrincipal α L v κ ≠ 0) :
    outerPotential ε α L v κ =
      ε ^ 2 * radialConjugationQ α (v (radialXi α L κ)) (radialXi α L κ) /
        (4 * outerPrincipal α L v κ) := by
  have hd : 0 < 1 - α * L * κ := by
    rw [sub_pos, ← radialKappa_radialXi hα hL hκ]
    exact mul_radial_kappa_lt_one hα hL hξ
  rw [outerPotential, radialConjugationQ, div_eq_mul_one_div (1 - _),
    inv_sinh_sq_radialXi hα hL hκ]
  field_simp [hP, hd.ne']
  rw [hA]
  ring


private theorem outerCutoff_range (κ : ℝ) :
    0 ≤ outerCoefficientCutoff κ ∧ outerCoefficientCutoff κ ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem outerCutoff_smooth : ContDiff ℝ ∞ outerCoefficientCutoff :=
  Real.smoothTransition.contDiff.comp (by
    exact (contDiff_const.mul contDiff_id).sub contDiff_const)

private theorem exists_outerCutoff_deriv_bound :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ κ, |deriv outerCoefficientCutoff κ| ≤ D := by
  have hc := (outerCutoff_smooth.of_le (show (1 : ℕ∞) ≤ ∞ by simp)).continuous_deriv
    (by norm_num)
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image hc.abs.continuousOn
    (K := Icc (1 / 4 : ℝ) (1 / 2))
  refine ⟨max 0 D, le_max_left .., fun κ => ?_⟩
  by_cases hκ : κ ∈ Icc (1 / 4 : ℝ) (1 / 2)
  · exact (hD (mem_image_of_mem _ hκ)).trans (le_max_right ..)
  have heq : deriv outerCoefficientCutoff κ = 0 := by
    by_cases hlo : κ < 1 / 4
    · have hz : outerCoefficientCutoff =ᶠ[𝓝 κ] fun _ => 0 :=
        (gt_mem_nhds hlo).mono fun t ht =>
          Real.smoothTransition.zero_of_nonpos (by linarith only [ht])
      rw [hz.deriv_eq, deriv_const]
    · have hhi : 1 / 2 < κ := lt_of_not_ge fun h => hκ ⟨le_of_not_gt hlo, h⟩
      have ho : outerCoefficientCutoff =ᶠ[𝓝 κ] fun _ => 1 :=
        (lt_mem_nhds hhi).mono fun t ht =>
          Real.smoothTransition.one_of_one_le (by linarith only [ht])
      rw [ho.deriv_eq, deriv_const]
  rw [heq, abs_zero]
  exact le_max_left ..

private theorem outerBlend_smooth {a κ : ℝ} {f : ℝ → ℝ}
    (h : 1 / 4 ≤ κ → ContDiffAt ℝ ∞ f κ) : ContDiffAt ℝ ∞ (outerBlend a f) κ := by
  by_cases hκ : 1 / 4 ≤ κ
  · exact contDiffAt_const.add (outerCutoff_smooth.contDiffAt.mul ((h hκ).sub contDiffAt_const))
  · exact contDiffAt_const.congr_of_eventuallyEq
      ((gt_mem_nhds (lt_of_not_ge hκ)).mono fun _ ht => outerBlend_eq_const ht.le)

private theorem outerBlend_deriv {a κ : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f κ) :
    deriv (outerBlend a f) κ = deriv outerCoefficientCutoff κ * (f κ - a) +
      outerCoefficientCutoff κ * deriv f κ := by
  have hc := (outerCutoff_smooth.differentiable (by simp) κ).hasDerivAt
  have hd := (hc.fun_mul (hf.hasDerivAt.sub_const a)).const_add a
  exact hd.deriv

private theorem outerBlend_deriv_le {a κ D : ℝ} {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f κ)
    (hD : |deriv outerCoefficientCutoff κ| ≤ D) :
    |deriv (outerBlend a f) κ| ≤ D * |f κ - a| + |deriv f κ| := by
  obtain ⟨hlo, hhi⟩ := outerCutoff_range κ
  rw [outerBlend_deriv hf]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hlo]
  exact add_le_add (mul_le_mul_of_nonneg_right hD (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hhi)

private theorem outerBlend_between {a κ lo hi : ℝ} {f : ℝ → ℝ}
    (ha : a ∈ Icc lo hi) (hf : f κ ∈ Icc lo hi) :
    outerBlend a f κ ∈ Icc lo hi := by
  obtain ⟨hc₀, hc₁⟩ := outerCutoff_range κ
  have h := fun {u w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) =>
    add_nonneg (mul_nonneg (sub_nonneg.mpr hc₁) hu) (mul_nonneg hc₀ hw)
  constructor
  · have hp := h (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hf.1)
    dsimp [outerBlend]
    linarith only [hp]
  · have hp := h (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hf.2)
    dsimp [outerBlend]
    linarith only [hp]

private theorem outerBlend_sub_abs_le {a κ M : ℝ} {f : ℝ → ℝ} (hf : |f κ - a| ≤ M) :
    |outerBlend a f κ - a| ≤ M := by
  have hc := outerCutoff_range κ
  rw [outerBlend, add_sub_cancel_left, abs_mul, abs_of_nonneg hc.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans hf

private theorem inv_sq_jet {a κ : ℝ} (ha : 0 ≤ a) (hd : 1 / 2 ≤ 1 - a * κ) :
    let f := fun t : ℝ => 1 / (1 - a * t) ^ 2
    HasDerivAt f (2 * a / (1 - a * κ) ^ 3) κ ∧
      |f κ| ≤ 4 ∧ |2 * a / (1 - a * κ) ^ 3| ≤ 16 * a := by
  have hp : 0 < 1 - a * κ := by linarith only [hd]
  refine ⟨?_, ?_, ?_⟩
  · have hd' := ((hasDerivAt_const_mul (x := κ) a).const_sub 1).pow 2
    refine ((hasDerivAt_const κ (1 : ℝ)).fun_div hd'
      (pow_ne_zero _ hp.ne')).congr_deriv ?_
    norm_num
    field_simp [hp.ne']
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos hp _)]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hd 2
    norm_num at h
    linarith only [h]
  · rw [abs_of_nonneg (by positivity), div_le_iff₀ (pow_pos hp _)]
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hd 3
    norm_num at h
    nlinarith only [mul_le_mul_of_nonneg_left h ha]

private theorem angular_jet {α L κ : ℝ} (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hL : 0 < L) (hL₁ : L ≤ 1) (hκ : 0 < κ) (ht : L * κ ≤ 1) :
    |outerAngular α L κ - 1| ≤ 16 * α ∧ |deriv (outerAngular α L) κ| ≤ 16 * α := by
  have ha : 0 ≤ α * L := by positivity
  have ha' : α * L ≤ α := mul_le_of_le_one_right hα.le hL₁
  have ht' : α * L * κ ≤ α := by
    rw [mul_assoc]
    exact mul_le_of_le_one_right hα.le ht
  have hd : 1 / 2 ≤ 1 - α * L * κ := by linarith only [ht', hα']
  have hd0 : 0 < 1 - α * L * κ := by linarith only [hd]
  obtain ⟨hder, hval, hderval⟩ := inv_sq_jet ha hd
  constructor
  · have hn : |(1 - α * L) ^ 2 - (1 - α * L * κ) ^ 2| ≤ 4 * α := by
      have hnon : 0 ≤ α * L * κ := by positivity
      have h₁ : |α * L * κ - α * L| ≤ 2 * α := by
        rw [abs_le]
        constructor <;> linarith only [ha, ha', hnon, ht']
      have h₂ : |2 - α * L - α * L * κ| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith only [ha, ha', hnon, ht', hα']
      rw [show (1 - α * L) ^ 2 - (1 - α * L * κ) ^ 2 =
        (α * L * κ - α * L) * (2 - α * L - α * L * κ) by ring, abs_mul]
      calc
        _ ≤ (2 * α) * 2 := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
        _ = _ := by ring
    rw [outerAngular, div_sub_one (pow_ne_zero 2 hd0.ne'), div_eq_mul_one_div, abs_mul]
    calc
      _ ≤ (4 * α) * 4 := mul_le_mul hn hval (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · have hcoef : |(1 - α * L) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith only [ha, ha', hα', sq_nonneg (α * L),
        mul_nonneg ha (show 0 ≤ 1 - α * L by linarith only [ha', hα'])]
    have h := hder.const_mul ((1 - α * L) ^ 2)
    have heq : outerAngular α L = fun t => (1 - α * L) ^ 2 * (1 / (1 - α * L * t) ^ 2) := by
      funext t
      rw [outerAngular, div_eq_mul_one_div]
    rw [heq, h.deriv, abs_mul]
    calc
      _ ≤ 1 * (16 * (α * L)) := mul_le_mul hcoef hderval (abs_nonneg _) zero_le_one
      _ ≤ 16 * α := by linarith only [ha']

private theorem potential_jet {ε α L κ m : ℝ} {P : ℝ → ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα : 0 < α) (hα' : α ≤ 1 / 2)
    (hL : 0 < L) (hL₁ : L ≤ 1) (ht : L * κ ≤ 1)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hP : m * ε ^ 2 ≤ P κ) (hPκ : P κ ≤ κ)
    (hPd : DifferentiableAt ℝ P κ) (hP' : |deriv P κ| ≤ 1) :
    let q := fun t => ε ^ 2 / 4 *
      ((4 * (α * L) * (t - P t) / (1 - α * L * t) ^ 2 + α ^ 2 * (3 - 2 * α)) / P t)
    |q κ| ≤ 200 * α / (m ^ 2 * ε ^ 2) ∧
      |deriv q κ| ≤ 200 * α / (m ^ 2 * ε ^ 2) := by
  let a := α * L
  let f := fun t : ℝ => 1 / (1 - a * t) ^ 2
  let N := fun t : ℝ => 4 * a * (t - P t) * f t + α ^ 2 * (3 - 2 * α)
  let Nd := 4 * a * (1 - deriv P κ) * f κ +
    4 * a * (κ - P κ) * (2 * a / (1 - a * κ) ^ 3)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha' : a ≤ α := mul_le_of_le_one_right hα.le hL₁
  have hak : a * κ ≤ α := by
    dsimp [a]
    rw [mul_assoc]
    exact mul_le_of_le_one_right hα.le ht
  obtain ⟨hf, hfv, hfd⟩ := inv_sq_jet ha (κ := κ) (by linarith only [hak, hα'])
  change |f κ| ≤ 4 at hfv
  have hpos : 0 < P κ := (mul_pos hm (pow_pos hε _)).trans_le hP
  have hN : HasDerivAt N Nd κ :=
    ((((hasDerivAt_id' κ).sub hPd.hasDerivAt).const_mul (4 * a)).fun_mul hf).add_const _
  have haP : |4 * a * (κ - P κ)| ≤ 4 * α := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hPκ))]
    have h := mul_nonneg ha hpos.le
    nlinarith only [hak, h]
  have hNval : |N κ| ≤ 20 * α := by
    have hterm : |α ^ 2 * (3 - 2 * α)| ≤ 3 * α := by
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hα']))]
      have h := mul_nonneg (sq_nonneg α) (show 0 ≤ 2 * α by positivity)
      have hsq := mul_le_of_le_one_right hα.le (show α ≤ 1 by linarith only [hα'])
      nlinarith only [h, hsq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h := mul_le_mul haP hfv (abs_nonneg _) (show 0 ≤ 4 * α by positivity)
    nlinarith only [h, hterm, hα]
  have hNdval : |Nd| ≤ 100 * α := by
    have hdiff : |1 - deriv P κ| ≤ 2 := by
      rw [abs_le]
      obtain ⟨hl, hu⟩ := abs_le.mp hP'
      constructor <;> linarith only [hl, hu]
    have h₁ : |4 * a * (1 - deriv P κ) * f κ| ≤ 32 * α := by
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 4 * a by positivity)]
      have h := mul_le_mul (show 4 * a ≤ 4 * α by linarith only [ha']) hdiff
        (abs_nonneg _) (show 0 ≤ 4 * α by positivity)
      have hh := mul_le_mul h hfv (abs_nonneg _) (show 0 ≤ 4 * α * 2 by positivity)
      linarith only [hh]
    have h₂ : |4 * a * (κ - P κ) * (2 * a / (1 - a * κ) ^ 3)| ≤ 32 * α := by
      rw [abs_mul]
      have hb : |2 * a / (1 - a * κ) ^ 3| ≤ 8 := by linarith only [hfd, ha', hα']
      have h := mul_le_mul haP hb (abs_nonneg _) (show 0 ≤ 4 * α by positivity)
      linarith only [h]
    exact (abs_add_le _ _).trans (by linarith only [h₁, h₂, hα])
  have hqeq : (fun t => ε ^ 2 / 4 *
      ((4 * (α * L) * (t - P t) / (1 - α * L * t) ^ 2 + α ^ 2 * (3 - 2 * α)) / P t)) =
      fun t => ε ^ 2 / 4 * (N t / P t) := by
    funext t
    dsimp [N, f, a]
    rw [div_eq_mul_one_div (4 * (α * L) * (t - P t))]
  rw [show (let q := fun t => ε ^ 2 / 4 *
      ((4 * (α * L) * (t - P t) / (1 - α * L * t) ^ 2 + α ^ 2 * (3 - 2 * α)) / P t)
      ; |q κ| ≤ 200 * α / (m ^ 2 * ε ^ 2) ∧
        |deriv q κ| ≤ 200 * α / (m ^ 2 * ε ^ 2)) = _ from rfl, hqeq]
  have hden : 0 < m ^ 2 * ε ^ 2 := by positivity
  have hsq : (m * ε ^ 2) ^ 2 ≤ P κ ^ 2 := pow_le_pow_left₀ (by positivity) hP 2
  have hs : m ^ 2 * ε ^ 2 ≤ m := by
    have ht : m * ε ^ 2 ≤ 1 := by
      have he2 : ε ^ 2 ≤ 1 := (pow_le_pow_left₀ hε.le hε₁ 2).trans_eq (one_pow _)
      exact (mul_le_of_le_one_right hm.le he2).trans hm₁
    nlinarith only [mul_le_of_le_one_right hm.le ht]
  have hratio : ε ^ 2 / P κ ≤ 1 / m := by
    apply (div_le_div_iff₀ hpos hm).2
    simpa only [one_mul, mul_one, mul_comm] using hP
  have hratio₂ : ε ^ 2 / P κ ^ 2 ≤ 1 / (m ^ 2 * ε ^ 2) := by
    apply (div_le_div_iff₀ (pow_pos hpos _) hden).2
    convert hsq using 1 <;> ring
  have hb (T : ℝ) (hT : 0 ≤ T) : T / m ≤ T / (m ^ 2 * ε ^ 2) :=
    div_le_div_of_nonneg_left hT hden hs
  constructor
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 / 4), abs_div, abs_of_pos hpos]
    calc
      _ = (ε ^ 2 / P κ) * (|N κ| / 4) := by ring
      _ ≤ (1 / m) * (20 * α / 4) :=
        mul_le_mul hratio (by linarith only [hNval]) (by positivity) (by positivity)
      _ ≤ 200 * α / (m ^ 2 * ε ^ 2) := by
        have hh := hb (20 * α / 4) (by positivity)
        have hh' := div_le_div_of_nonneg_right
          (show 20 * α / 4 ≤ 200 * α by linarith only [hα]) hden.le
        rw [show 1 / m * (20 * α / 4) = (20 * α / 4) / m by ring]
        exact hh.trans hh'
  · rw [((hN.fun_div hPd.hasDerivAt hpos.ne').const_mul (ε ^ 2 / 4)).deriv]
    have heq : ε ^ 2 / 4 * ((Nd * P κ - N κ * deriv P κ) / P κ ^ 2) =
        (ε ^ 2 / P κ) * (Nd / 4) - (ε ^ 2 / P κ ^ 2) * (N κ * deriv P κ / 4) := by
      field_simp [hpos.ne']
    rw [heq, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ ε ^ 2 / P κ by positivity),
      abs_of_nonneg (show 0 ≤ ε ^ 2 / P κ ^ 2 by positivity), abs_div, abs_div, abs_mul]
    rw [abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    have hterm : |N κ| * |deriv P κ| ≤ 20 * α :=
      (mul_le_of_le_one_right (abs_nonneg _) hP').trans hNval
    have hl := mul_le_mul hratio (show |Nd| / 4 ≤ 100 * α / 4 by linarith only [hNdval])
      (show 0 ≤ |Nd| / 4 by positivity) (show 0 ≤ 1 / m by positivity)
    have hr := mul_le_mul hratio₂ (show |N κ| * |deriv P κ| / 4 ≤ 20 * α / 4 by
      linarith only [hterm]) (by positivity) (by positivity)
    have hh := hb (100 * α / 4) (by positivity)
    calc
      _ ≤ (100 * α / 4) / (m ^ 2 * ε ^ 2) + (20 * α / 4) / (m ^ 2 * ε ^ 2) := by
        rw [show (100 * α / 4) / (m ^ 2 * ε ^ 2) =
          (1 / (m ^ 2 * ε ^ 2)) * (100 * α / 4) by ring,
          show (20 * α / 4) / (m ^ 2 * ε ^ 2) =
          (1 / (m ^ 2 * ε ^ 2)) * (20 * α / 4) by ring]
        exact add_le_add (hl.trans (by convert hh using 1 <;> ring)) hr
      _ ≤ _ := by
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ hden.le
        linarith only [hα]


private theorem outerPrincipal_smooth {α L κ : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) (hξ : 0 < radialXi α L κ)
    (hv : ContDiff ℝ ∞ v)
    (hval : ∀ s : ℝ, 0 < s → 0 < v s ∧ v s < 1) :
    ContDiffAt ℝ ∞ (outerPrincipal α L v) κ := by
  have hxi := contDiffAt_radial_xi hα hL hκ
  have hvx := hv.contDiffAt.comp κ hxi
  have hd : 1 - v (radialXi α L κ) ^ 2 ≠ 0 := by
    obtain ⟨h₀, h₁⟩ := hval _ hξ
    have h := mul_pos (sub_pos.mpr h₁) (show 0 < 1 + v (radialXi α L κ) by
      linarith only [h₀])
    nlinarith only [h]
  have hs : ContDiffAt ℝ ∞
      (fun t => t * radialA α (v (radialXi α L t))) κ := by
    unfold radialA
    exact contDiffAt_id.mul
      ((contDiffAt_const.sub (contDiffAt_const.mul (hvx.pow 2))).div
        (contDiffAt_const.sub (hvx.pow 2)) hd)
  apply hs.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hκ, hxi.continuousAt (Ioi_mem_nhds hξ)] with s hs₀ hsξ
  exact outerPrincipal_eq_mul_radialA hα hL hs₀ (hval _ hsξ).1 (hval _ hsξ).2

private theorem outerPrincipal_deriv_le {α L κ C : ℝ} {v : ℝ → ℝ}
    (hL : 0 < L) (hκ : 0 < κ) (hP : DifferentiableAt ℝ (outerPrincipal α L v) κ)
    (h : |radialLogDeriv 1 (fun t => outerPrincipal α L v t - 2 * L * t ^ 2) κ| ≤
      C * L ^ 2 * κ ^ 3) :
    |deriv (outerPrincipal α L v) κ| ≤ 4 * (L * κ) + C * (L * κ) ^ 2 := by
  have hd := ((hasDerivAt_id' κ).pow 2).const_mul (2 * L)
  have hd' : HasDerivAt (fun t : ℝ => 2 * L * t ^ 2) (4 * L * κ) κ := by
    convert hd using 1
    norm_num
    ring
  rw [radial_log_deriv_succ, radial_log_deriv_zero, (hP.hasDerivAt.fun_sub hd').deriv,
    abs_mul, abs_of_pos hκ] at h
  have hh : |deriv (outerPrincipal α L v) κ - 4 * L * κ| ≤ C * (L * κ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ hκ).mp
    convert h using 1
    ring
  have ht := abs_add_le (deriv (outerPrincipal α L v) κ - 4 * L * κ) (4 * L * κ)
  rw [sub_add_cancel, abs_of_nonneg (by positivity : 0 ≤ 4 * L * κ)] at ht
  linarith only [ht, hh]

private theorem outerAngular_smooth {α L κ : ℝ} (hd : 1 - α * L * κ ≠ 0) :
    ContDiffAt ℝ ∞ (outerAngular α L) κ := by
  unfold outerAngular
  exact contDiffAt_const.div
    ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow 2) (pow_ne_zero _ hd)

private theorem outerPotential_smooth {ε α L κ : ℝ} {v : ℝ → ℝ}
    (hd : 1 - α * L * κ ≠ 0) (hP : outerPrincipal α L v κ ≠ 0)
    (hs : ContDiffAt ℝ ∞ (outerPrincipal α L v) κ) :
    ContDiffAt ℝ ∞ (outerPotential ε α L v) κ := by
  unfold outerPotential
  have hden : ContDiffAt ℝ ∞ (fun t : ℝ => (1 - α * L * t) ^ 2) κ :=
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow 2
  exact contDiffAt_const.mul
    (((((contDiffAt_const.mul (contDiffAt_id.sub hs)).div hden
      (pow_ne_zero 2 hd)).add contDiffAt_const).div hs hP))

private theorem outerBlend_deriv_below {a κ : ℝ} {f : ℝ → ℝ} (hκ : κ < 1 / 4) :
    deriv (outerBlend a f) κ = 0 := by
  have hh : outerBlend a f =ᶠ[𝓝 κ] fun _ => a :=
    (gt_mem_nhds hκ).mono fun _ ht => outerBlend_eq_const ht.le
  rw [hh.deriv_eq, deriv_const]

private theorem outerBlend_deriv_above {a κ : ℝ} {f : ℝ → ℝ} (hκ : 1 / 2 < κ) :
    deriv (outerBlend a f) κ = deriv f κ := by
  have hh : outerBlend a f =ᶠ[𝓝 κ] f :=
    (lt_mem_nhds hκ).mono fun _ ht => outerBlend_eq_physical ht.le
  exact hh.deriv_eq

private theorem scaled_deriv_eq {ε x : ℝ} {f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f (1 + ε * x)) :
    deriv (fun t => f (1 + ε * t)) x = ε * deriv f (1 + ε * x) := by
  rw [mul_comm]
  exact (hf.hasDerivAt.comp x ((hasDerivAt_const_mul (x := x) ε).const_add 1)).deriv

private theorem outer_speed_bounds {α : ℝ} (hα : 0 < α) (hsmall : α ≤ 1 / 20) :
    (9 / 10 ≤ Real.sqrt (1 + 2 * α) ∧ Real.sqrt (1 + 2 * α) ≤ 11 / 10) ∧
      (9 / 10 ≤ radialConjugationB α ∧ radialConjugationB α ≤ 11 / 10) := by
  have hs₀ := Real.sqrt_nonneg (1 + 2 * α)
  have hs₁ : 1 ≤ Real.sqrt (1 + 2 * α) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show (1 : ℝ) ≤ 1 + 2 * α by linarith only [hα])
  have hs₃ : Real.sqrt (1 + 2 * α) ≤ 11 / 10 := by
    calc
      _ ≤ Real.sqrt ((11 / 10 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hsmall])
      _ = _ := Real.sqrt_sq (by norm_num)
  unfold radialConjugationB
  refine ⟨⟨by linarith only [hs₁], hs₃⟩, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hs₁ (show 0 ≤ 1 - α by linarith only [hsmall])
    linarith only [hh, hsmall]
  · exact (mul_le_of_le_one_right hs₀ (by linarith only [hα])).trans hs₃


private theorem outerBlend_small {a κ D E : ℝ} {f : ℝ → ℝ}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hcut : |deriv outerCoefficientCutoff κ| ≤ D)
    (hf : 1 / 4 ≤ κ → DifferentiableAt ℝ f κ ∧ |f κ - a| ≤ E ∧ |deriv f κ| ≤ E) :
    |outerBlend a f κ - a| ≤ (D + 1) * E ∧
      |deriv (outerBlend a f) κ| ≤ (D + 1) * E := by
  have hr : 0 ≤ (D + 1) * E := by positivity
  by_cases hk : 1 / 4 ≤ κ
  · obtain ⟨hd, hval, hder⟩ := hf hk
    exact ⟨(outerBlend_sub_abs_le hval).trans (by nlinarith only [mul_nonneg hD hE]),
      (outerBlend_deriv_le hd hcut).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left hval hD, hder])⟩
  · rw [outerBlend_eq_const (le_of_not_ge hk), outerBlend_deriv_below (lt_of_not_ge hk),
      sub_self, abs_zero]
    exact ⟨hr, hr⟩

/-- For small rounded scales the extended coefficients satisfy the closed-annulus
bounds used in the outer pairing. The weight-dependent potential budget holds
for every weight gradient bounded by `ε⁴/1000`. The final identities give the
unextended coefficients throughout the physical part, including the interface. -/
theorem eventually_radialOuterCoefficients {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      let a := -3 * K / ε
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
        |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
        ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
          (∀ t : ℝ, 0 < t →
            DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
              ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
          (∀ t : ℝ, 0 < t → (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
          let c := radialOuterCoefficients ε ℓ α v
          0 < c.eps ∧ c.eps ≤ 1 ∧ 0 < c.lam ∧ 1 ≤ c.K ∧ c.lam * c.K ≤ 1 / 250 ∧
          a ≤ c.xc ∧ c.xc - a ≤ 4 * c.K / c.eps ∧
          c.P a = ε ^ 2 ∧ c.b a = 1 ∧ c.q a = 0 ∧
          (9 / 10 ≤ c.k ∧ c.k ≤ 11 / 10) ∧ (9 / 10 ≤ c.B ∧ c.B ≤ 11 / 10) ∧
          (∀ x ∈ Icc a c.xc,
            ContDiffAt ℝ ∞ c.P x ∧ ContDiffAt ℝ ∞ c.b x ∧ ContDiffAt ℝ ∞ c.q x ∧
            min 1 (ℓ / 16) * ε ^ 2 ≤ c.P x ∧ c.P x ≤ K / 10 ∧
            |deriv c.P x| ≤ ε / 10 ∧
            9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10 ∧ |deriv c.b x| ≤ ε * c.lam / 10 ∧
            |c.b x - 1| ≤ ε ^ 5 / 1000 ∧
            |c.q x| ≤ ε ^ 5 / 1000 ∧ |deriv c.q x| ≤ ε ^ 5 / 1000 ∧
            ∀ g : ℝ, g ≤ ε ^ 4 / 1000 →
              g ≤ ε * c.lam / (20 * K) ∧
              |deriv c.q x| / 2 + ε * c.lam * |c.q x| + ε * c.lam * g / 6 ≤
                ε ^ 3 / (160 * K ^ 2)) ∧
          (∀ x ∈ Icc ((1 / 2 - 1) / ε) c.xc,
            let κ := 1 + ε * x
            let ξ := radialXi α L κ
            let J := Real.sinh (radialXi α L 1)
            let A := radialA α (v ξ)
            c.P x = κ * A ∧
            c.b x = (A / Real.sinh ξ ^ 2) * J ^ 2 / c.P x ∧
            c.q x = ε ^ 2 * radialConjugationQ α (v ξ) ξ / (4 * c.P x)) := by
  obtain ⟨C, hC, hlogP⟩ := exists_eventually_radial_principal_logDeriv_bound 1
  obtain ⟨D, hD, hcut⟩ := exists_outerCutoff_deriv_bound
  let m := min 1 (ℓ / 16)
  have hm : 0 < m := lt_min zero_lt_one (by positivity)
  have hm₁ : m ≤ 1 := min_le_left _ _
  let M := (D + 1) * (200 / m ^ 2)
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hLK := tendsto_sq_mul_radialCut_zero ℓ
  have hLKsmall := hLK.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 30 by norm_num))
  have hDK : Tendsto (fun ε => 4 * ((ε ^ 2 * ℓ) * radialCut ε) +
      C * ((ε ^ 2 * ℓ) * radialCut ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
      (hLK.const_mul 4).add ((hLK.pow 2).const_mul C)
  have hDT : Tendsto (fun ε : ℝ => D * (ε ^ 2 + 3 * (ε ^ 2 * ℓ) / 4))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, mul_zero, zero_div, add_zero]
      using ((he.pow 2).add (((he.pow 2).mul_const ℓ).const_mul 3 |>.div_const 4)).const_mul D
  have hMε := (he.const_mul M).eventually (Iio_mem_nhds
    (show M * 0 < 1 / 1000 by rw [mul_zero]; norm_num))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    he.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
    tendsto_radialCut_atTop.eventually_ge_atTop 1, hLKsmall,
    hDK.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num)),
    hDT.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num)),
    tendsto_mul_radialCut_zero.eventually (Iio_mem_nhds zero_lt_one),
    hMε, eventually_rounded_radial_scale_le_pow hℓ 8,
    eventually_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 4),
    hlogP ℓ (1 / 4) hℓ (by norm_num),
    eventually_outer_multiplier_mul_radialCut_le] with
    ε hε hεsmall hK hLKsmall hDK hDT hεK hMε hround8 hprincipal hdP hLamK
  intro L K a α hα hαhalf hround hlog v hvs hv hcompare c
  change 0 < ε at hε
  change ε < 1 / 10 at hεsmall
  have he₁ : ε ≤ 1 := by linarith only [hεsmall]
  have hL : 0 < L := mul_pos (pow_pos hε _) hℓ
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hL₁ : L ≤ 1 := by
    have hh : L ≤ L * K := le_mul_of_one_le_right hL.le hK
    linarith only [hh, (show L * K < 1 / 30 from hLKsmall)]
  have hαpow : α ≤ ε ^ 8 := hround8 α hα hround
  have hep (n : ℕ) (hn : 1 ≤ n) : ε ^ n ≤ ε :=
    (pow_le_pow_of_le_one hε.le he₁ hn).trans_eq (pow_one _)
  have hαsmall : α ≤ 1 / 20 := by
    have h8 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le he₁ (by norm_num)
    have h2 : ε ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hεsmall.le _
    linarith only [hαpow, h8, h2]
  have hE :
      (D + 1) * (200 * α / (m ^ 2 * ε ^ 2)) ≤ ε ^ 5 / 1000 := by
    calc
      _ ≤ (D + 1) * (200 * ε ^ 8 / (m ^ 2 * ε ^ 2)) := by gcongr
      _ = (M * ε) * ε ^ 5 := by dsimp [M]; field_simp [hε.ne', hm.ne']
      _ ≤ (1 / 1000) * ε ^ 5 :=
        mul_le_mul_of_nonneg_right (show M * ε ≤ 1 / 1000 from hMε.le) (by positivity)
      _ = ε ^ 5 / 1000 := by ring
  let P := outerPrincipal α L v
  let b := outerAngular α L
  let q := outerPotential ε α L v
  let E := 200 * α / (m ^ 2 * ε ^ 2)
  have hE₀ : 0 ≤ E := by dsimp [E]; positivity
  have hsmallAngular : 16 * α ≤ E := by
    have hme : m ^ 2 * ε ^ 2 ≤ 1 := by
      have hm2 : m ^ 2 ≤ 1 := (pow_le_pow_left₀ hm.le hm₁ 2).trans_eq (one_pow _)
      have he2 : ε ^ 2 ≤ 1 := (pow_le_pow_left₀ hε.le he₁ 2).trans_eq (one_pow _)
      exact (mul_le_of_le_one_right (sq_nonneg _) he2).trans hm2
    dsimp [E]
    apply (le_div_iff₀ (by positivity)).2
    exact (mul_le_of_le_one_right (by positivity) hme).trans (by linarith only [hα])
  have hv01 (t : ℝ) (ht : 0 < t) : 0 < v t ∧ v t < 1 :=
    ⟨(hv t ht).2.1, (hv t ht).2.2.1.trans (sub_lt_self _ hα)⟩
  have hphys (κ : ℝ) (hk : κ ∈ Icc (1 / 4) K) :
      0 < radialXi α L κ ∧ ContDiffAt ℝ ∞ P κ ∧ ContDiffAt ℝ ∞ b κ ∧
      ContDiffAt ℝ ∞ q κ ∧ m * ε ^ 2 ≤ P κ ∧ P κ ≤ 3 * L * κ ^ 2 ∧
      |deriv P κ| ≤ 1 / 20 ∧ |b κ - 1| ≤ E ∧ |deriv b κ| ≤ E ∧
      |q κ| ≤ E ∧ |deriv q κ| ≤ E := by
    have hκ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hk.1
    have hk' : κ ∈ Icc (1 / 4) (8 * K) := ⟨hk.1, by linarith only [hk.2, hKpos]⟩
    obtain ⟨hξ, _, _, _, _, _, hPlo, hPhi⟩ :=
      hprincipal α hα hαhalf hround hlog v hv hcompare κ hk'
    change L * κ ^ 2 ≤ P κ at hPlo
    change P κ ≤ 3 * L * κ ^ 2 at hPhi
    have hLk := mul_le_mul_of_nonneg_left hk.2 hL.le
    have ht : L * κ ≤ 1 / 30 := hLk.trans (show L * K < 1 / 30 from hLKsmall).le
    have hd : 1 - α * L * κ ≠ 0 := by
      have hh := mul_le_mul_of_nonneg_left ht hα.le
      rw [← mul_assoc] at hh
      linarith only [hh, hαsmall]
    have hPsmall : m * ε ^ 2 ≤ P κ := by
      have hκsq : (1 / 4 : ℝ) ^ 2 ≤ κ ^ 2 := pow_le_pow_left₀ (by norm_num) hk.1 2
      calc
        _ ≤ (ℓ / 16) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = L * (1 / 4) ^ 2 := by dsimp [L]; ring
        _ ≤ L * κ ^ 2 := mul_le_mul_of_nonneg_left hκsq hL.le
        _ ≤ _ := hPlo
    have hPpos : 0 < P κ := (mul_pos hm (pow_pos hε _)).trans_le hPsmall
    have hPs := outerPrincipal_smooth hα hL hκ hξ hvs hv01
    have hPd := hPs.differentiableAt (by simp)
    have hPder : |deriv P κ| ≤ 1 / 20 := by
      have hp := outerPrincipal_deriv_le hL hκ hPd (hdP α hα hαhalf hround hlog v hvs hv hcompare κ hk')
      have hsq := pow_le_pow_left₀ (show 0 ≤ L * κ by positivity) hLk 2
      have hh := add_le_add (mul_le_mul_of_nonneg_left hLk (by norm_num : (0 : ℝ) ≤ 4))
        (mul_le_mul_of_nonneg_left hsq hC)
      exact hp.trans (hh.trans (show 4 * (L * K) + C * (L * K) ^ 2 < 1 / 20 from hDK).le)
    have hPκ : P κ ≤ κ := by
      have hh := mul_le_mul_of_nonneg_right ht hκ.le
      nlinarith only [hPhi, hh, hκ]
    have ht₁ : L * κ ≤ 1 := ht.trans (by norm_num)
    obtain ⟨hbv, hbd⟩ := angular_jet hα hαhalf.le hL hL₁ hκ ht₁
    obtain ⟨hqv, hqd⟩ := potential_jet hε he₁ hα hαhalf.le hL hL₁ ht₁ hm hm₁ hPsmall
      hPκ hPd (hPder.trans (by norm_num))
    exact ⟨hξ, hPs, outerAngular_smooth hd, outerPotential_smooth hd hPpos.ne' hPs, hPsmall,
      hPhi, hPder, hbv.trans hsmallAngular, hbd.trans hsmallAngular, hqv, hqd⟩
  have hLam : 0 < c.lam := Real.rpow_pos_of_pos hε _
  have hLam₁ : c.lam ≤ 1 := Real.rpow_le_one hε.le he₁ (by norm_num)
  have heLam : ε ≤ c.lam := by
    change ε ≤ ε ^ (3 / 64 : ℝ)
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε he₁
      (show (3 / 64 : ℝ) ≤ 1 by norm_num)
  have hend := outer_annulus_endpoints hε hK
  have hca : 1 + ε * a = 1 - 3 * K := by
    dsimp [a]
    field_simp [hε.ne']
    ring
  have ha := radialOuterCoefficients_eq_const (ℓ := ℓ) (α := α) (v := v)
    (x := a) (show 1 + ε * a ≤ 1 / 4 by rw [hca]; linarith only [hK])
  obtain ⟨hk, hB⟩ := outer_speed_bounds hα hαsmall
  refine ⟨hε, he₁, hLam, hK, hLamK, hend.1, hend.2, ha.1, ha.2.1, ha.2.2, hk, hB, ?_, ?_⟩
  · intro x hx
    let κ := 1 + ε * x
    have hκK : κ ≤ K := by
      have hh := (le_div_iff₀ hε).mp (show x ≤ (K - 1) / ε from hx.2)
      dsimp [κ]
      linarith only [hh]
    have hbP : ContDiffAt ℝ ∞ (outerBlend (ε ^ 2) P) κ :=
      outerBlend_smooth fun hh => (hphys κ ⟨hh, hκK⟩).2.1
    have hbb : ContDiffAt ℝ ∞ (outerBlend 1 b) κ :=
      outerBlend_smooth fun hh => (hphys κ ⟨hh, hκK⟩).2.2.1
    have hbq : ContDiffAt ℝ ∞ (outerBlend 0 q) κ :=
      outerBlend_smooth fun hh => (hphys κ ⟨hh, hκK⟩).2.2.2.1
    have hs : ContDiffAt ℝ ∞ (fun t : ℝ => 1 + ε * t) x :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    have hPderEq : deriv c.P x = ε * deriv (outerBlend (ε ^ 2) P) κ :=
      scaled_deriv_eq (hbP.differentiableAt (by simp))
    have hbderEq : deriv c.b x = ε * deriv (outerBlend 1 b) κ :=
      scaled_deriv_eq (hbb.differentiableAt (by simp))
    have hqderEq : deriv c.q x = ε * deriv (outerBlend 0 q) κ :=
      scaled_deriv_eq (hbq.differentiableAt (by simp))
    have hconst : ε ^ 2 ∈ Icc (m * ε ^ 2) (K / 10) :=
      ⟨mul_le_of_le_one_left (sq_nonneg _) hm₁, by
        linarith only [hep 2 (by norm_num), hεsmall, hK]⟩
    have hPbounds : c.P x ∈ Icc (m * ε ^ 2) (K / 10) ∧ |deriv c.P x| ≤ ε / 10 := by
      rw [hPderEq, abs_mul, abs_of_pos hε]
      by_cases hlo : 1 / 4 ≤ κ
      · obtain ⟨_, hPs, _, _, hPl, hPh, hPd, _, _, _, _⟩ := hphys κ ⟨hlo, hκK⟩
        have hκ₀ : 0 ≤ κ := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hlo
        have hX : P κ ≤ K / 10 := by
          have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ₀ hκK 2)
            (show 0 ≤ 3 * L by positivity)
          have hh' := mul_le_mul_of_nonneg_right (show L * K < 1 / 30 from hLKsmall).le hKpos.le
          nlinarith only [hPh, hh, hh']
        refine ⟨outerBlend_between hconst ⟨hPl, hX⟩, ?_⟩
        have hd : |deriv (outerBlend (ε ^ 2) P) κ| ≤ 1 / 10 := by
          by_cases hhi : 1 / 2 < κ
          · rw [outerBlend_deriv_above hhi]
            exact hPd.trans (by norm_num)
          · have hval : |P κ - ε ^ 2| ≤ ε ^ 2 + 3 * L / 4 := by
              have hh := mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hκ₀ (le_of_not_gt hhi) 2) (show 0 ≤ 3 * L by positivity)
              rw [abs_le]
              obtain hPl₀ := (mul_nonneg hm.le (sq_nonneg ε)).trans hPl
              constructor <;> linarith only [hPl₀, hh, hPh, hL, sq_nonneg ε]
            have hh := outerBlend_deriv_le (a := ε ^ 2) (hPs.differentiableAt (by simp)) (hcut κ)
            have hh' := mul_le_mul_of_nonneg_left hval hD
            linarith only [hh, hh', hPd, (show D * (ε ^ 2 + 3 * L / 4) < 1 / 20 from hDT)]
        calc
          _ ≤ ε * (1 / 10) := mul_le_mul_of_nonneg_left hd hε.le
          _ = _ := by ring
      · change outerBlend (ε ^ 2) P κ ∈ _ ∧ _
        rw [outerBlend_eq_const (le_of_not_ge hlo), outerBlend_deriv_below (lt_of_not_ge hlo)]
        exact ⟨hconst, by rw [abs_zero, mul_zero]; positivity⟩
    have hbnds := outerBlend_small hD hE₀ (hcut κ) (a := 1) fun hh => by
      obtain ⟨_, _, hs, _, _, _, _, hv, hd, _, _⟩ := hphys κ ⟨hh, hκK⟩
      exact ⟨hs.differentiableAt (by simp), hv, hd⟩
    have hqnds := outerBlend_small hD hE₀ (hcut κ) (a := 0) fun hh => by
      obtain ⟨_, _, _, hs, _, _, _, _, _, hv, hd⟩ := hphys κ ⟨hh, hκK⟩
      exact ⟨hs.differentiableAt (by simp), by rw [sub_zero]; exact hv, hd⟩
    have hbval : |c.b x - 1| ≤ ε ^ 5 / 1000 := hbnds.1.trans hE
    have hqval : |c.q x| ≤ ε ^ 5 / 1000 := by
      have hh := hqnds.1.trans hE
      rw [sub_zero] at hh
      exact hh
    have hbval' : |deriv c.b x| ≤ ε * c.lam / 10 := by
      rw [hbderEq, abs_mul, abs_of_pos hε]
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ hε.le
      have hh := hbnds.2.trans hE
      linarith only [hh, hep 5 (by norm_num), heLam, hε]
    have hqval' : |deriv c.q x| ≤ ε ^ 5 / 1000 := by
      rw [hqderEq, abs_mul, abs_of_pos hε]
      exact (mul_le_of_le_one_left (abs_nonneg _) he₁).trans (hqnds.2.trans hE)
    have ⟨hbl, hbh⟩ := abs_le.mp hbval
    have he5 := (hep 5 (by norm_num)).trans he₁
    have hPsx := hbP.comp x hs
    have hbsx := hbb.comp x hs
    have hqsx := hbq.comp x hs
    refine ⟨hPsx, hbsx, hqsx, hPbounds.1.1, hPbounds.1.2,
      hPbounds.2, by linarith only [hbl, he5], by linarith only [hbh, he5],
      hbval', hbval, hqval, hqval', ?_⟩
    intro g hg
    have hεK' : ε * K ≤ 1 := (show ε * K < 1 from hεK).le
    have hLamE : ε * c.lam ≤ ε := mul_le_of_le_one_right hε.le hLam₁
    have hLamE' : ε * c.lam ≤ 1 := hLamE.trans he₁
    have hW : ε * c.lam * g ≤ ε ^ 5 / 1000 := by
      calc
        _ ≤ (ε * c.lam) * (ε ^ 4 / 1000) :=
          mul_le_mul_of_nonneg_left hg (by positivity)
        _ ≤ ε * (ε ^ 4 / 1000) := mul_le_mul_of_nonneg_right hLamE (by positivity)
        _ = _ := by ring
    have hqW : ε * c.lam * |c.q x| ≤ ε ^ 5 / 1000 :=
      (mul_le_of_le_one_left (abs_nonneg _) hLamE').trans hqval
    constructor
    · apply le_trans hg
      apply (le_div_iff₀ (by positivity : 0 < 20 * K)).2
      have hm := mul_le_mul_of_nonneg_left hεK' (show 0 ≤ ε ^ 3 by positivity)
      have hε3 : ε ^ 3 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le he₁ (by norm_num)
      have hh := mul_le_mul_of_nonneg_left heLam hε.le
      nlinarith only [hm, hε3, hh, sq_nonneg ε]
    · have hbudget : ε ^ 5 / 160 ≤ ε ^ 3 / (160 * K ^ 2) := by
        apply (le_div_iff₀ (by positivity : 0 < 160 * K ^ 2)).2
        have hh : (ε * K) ^ 2 ≤ 1 :=
          (pow_le_pow_left₀ (by positivity) hεK' 2).trans_eq (one_pow _)
        convert mul_le_mul_of_nonneg_left hh (show 0 ≤ ε ^ 3 by positivity) using 1 <;> ring
      exact (show _ ≤ ε ^ 5 / 160 by
        linarith only [hqval', hqW, hW, pow_nonneg hε.le 5]).trans hbudget
  · intro x hx κ ξ J A
    have hlo : 1 / 2 ≤ κ := by
      have hh := (div_le_iff₀ hε).mp hx.1
      dsimp [κ]
      linarith only [hh]
    have hhi : κ ≤ K := by
      have hh := (le_div_iff₀ hε).mp (show x ≤ (K - 1) / ε from hx.2)
      dsimp [κ]
      linarith only [hh]
    have hk₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hlo
    obtain ⟨hξ, _, _, _, hloP, _⟩ := hphys κ ⟨(by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hlo, hhi⟩
    have hξ₁ := (hphys 1 ⟨by norm_num, hK⟩).1
    have hPnz : P κ ≠ 0 := ((mul_pos hm (pow_pos hε _)).trans_le hloP).ne'
    have heq := radialOuterCoefficients_eq_physical (ℓ := ℓ) (α := α) (v := v) hlo
    have hA := outerPrincipal_eq_mul_radialA hα hL hk₀ (hv01 ξ hξ).1 (hv01 ξ hξ).2
    refine ⟨heq.1.trans hA, ?_, ?_⟩
    · rw [heq.1, heq.2.1]
      exact outerAngular_eq_radial_ratio hα hL hk₀ hξ hξ₁ hA hPnz
    · rw [heq.1, heq.2.2]
      exact outerPotential_eq_radial_ratio hα hL hk₀ hξ hA hPnz

/-- At the joining point the coefficients take their physical values at
`κ = K`, and the time multiplier has value `-λ`. -/
theorem radialOuterCoefficients_at_interface {ε ℓ α : ℝ} {v : ℝ → ℝ}
    (hε : ε ≠ 0) (hK : 1 ≤ radialCut ε) :
    let c := radialOuterCoefficients ε ℓ α v
    let L := ε ^ 2 * ℓ
    c.P c.xc = outerPrincipal α L v c.K ∧
    c.b c.xc = outerAngular α L c.K ∧
    c.q c.xc = outerPotential ε α L v c.K ∧ c.eta c.xc = -c.lam := by
  intro c L
  have hκ : 1 + ε * c.xc = c.K := by
    change 1 + ε * ((radialCut ε - 1) / ε) = radialCut ε
    field_simp [hε]
    ring
  have he := radialOuterCoefficients_eq_physical (ℓ := ℓ) (α := α) (v := v) (x := c.xc)
    (show 1 / 2 ≤ 1 + ε * c.xc by rw [hκ]; exact (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hK)
  change c.P c.xc = outerPrincipal α L v (1 + ε * c.xc) ∧
    c.b c.xc = outerAngular α L (1 + ε * c.xc) ∧
    c.q c.xc = outerPotential ε α L v (1 + ε * c.xc) at he
  rw [hκ] at he
  exact ⟨he.1, he.2.1, he.2.2, by
    simp only [OuterCoefficients.eta, sub_self, mul_zero, zero_div, add_zero, mul_one]⟩

end NLW
