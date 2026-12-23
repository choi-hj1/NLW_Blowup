module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The quadratic form of the expansion rate in the core

Section 7.7, the estimates after (7.29). Let `B` be the inverse hyperbolic metric, `H` the Hessian
of the graph, `a` its differential, with `W = 1 - B(a, a) > 0`, and let `U` satisfy `B(U, U) - B(a,
U)² = W`. If `a` and `H` are within `e₀` of the differential `u e` and the Hessian `u' e ⊗ e + u c
(B - e ⊗ e)` of a radial graph, then `H(U, U) - H(a, a)` is bounded below, under the further
conditions on `u`, `u'`, `c` and `e₀` listed in the two theorems. The apparent factor `1 / W`
cancels in the direction of `a`.

* `core_form_lower_outer`: for `u ≥ 1/2`, with the angular gap `g`.
* `core_form_lower_center`: for `u ≤ 1/2`.
-/

public section

open LinearMap (BilinForm)

namespace NLW

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B H : BilinForm ℝ V}

/-- The Cauchy–Schwarz inequality for a nonnegative symmetric form. -/
theorem coreForm_sq_le (hB : ∀ p q, B p q = B q p) (hB₀ : ∀ p, 0 ≤ B p p) (p q : V) :
    B p q ^ 2 ≤ B p p * B q q := by
  have h (t : ℝ) : 0 ≤ B p p + 2 * t * B p q + t ^ 2 * B q q := by
    have h₁ := hB₀ (p + t • q)
    have e : B (p + t • q) (p + t • q) = B p p + 2 * t * B p q + t ^ 2 * B q q := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB q p]
      ring
    rwa [e] at h₁
  rcases (hB₀ q).eq_or_lt with h₀ | h₀
  · have h₁ := h (-(B p p + 1) / (2 * B p q))
    rw [← h₀] at h₁ ⊢
    by_contra! hc
    have hne : B p q ≠ 0 := by
      intro hz
      rw [hz] at hc
      simp at hc
    have e : 2 * (-(B p p + 1) / (2 * B p q)) * B p q = -(B p p + 1) := by field_simp
    rw [e] at h₁
    linarith only [h₁]
  · have h₁ := h (-(B p q) / B q q)
    have e : B p p + 2 * (-(B p q) / B q q) * B p q + (-(B p q) / B q q) ^ 2 * B q q =
        B p p - B p q ^ 2 / B q q := by
      field_simp
      ring
    rw [e, sub_nonneg, div_le_iff₀ h₀] at h₁
    exact h₁

variable {a e U : V} {u u' c W e₀ g : ℝ}

/-- The absolute form of the inequality with a bound for one factor. -/
private theorem abs_form_le (hB : ∀ p q, B p q = B q p) (hB₀ : ∀ p, 0 ≤ B p p) {p q : V} {x : ℝ}
    (hx : 0 ≤ x) (hp : B p p ≤ x ^ 2) (hq : B q q ≤ 1) : |B p q| ≤ x := by
  refine abs_le_of_sq_le_sq ((coreForm_sq_le hB hB₀ p q).trans ?_) hx
  calc B p p * B q q ≤ x ^ 2 * 1 := mul_le_mul hp hq (hB₀ q) (sq_nonneg x)
    _ = x ^ 2 := mul_one _

/-- **The core form away from the center** (after (7.29)). The angular gap is the hypothesis `hgap`.
The two error terms are those of the paper after division by `W²`. -/
theorem core_form_lower_outer (hB : ∀ p q, B p q = B q p) (hB₀ : ∀ p, 0 ≤ B p p)
    (hHs : ∀ p q, H p q = H q p) (he : B e e = 1) (hρ : B (a - u • e) (a - u • e) ≤ e₀ ^ 2)
    (hWd : W = 1 - B a a) (hW : 0 < W) (hU : B U U - B a U ^ 2 = W)
    (hH : ∀ p q, |H p q - (u' * (B e p * B e q) + u * c * (B p q - B e p * B e q))| ≤
      e₀ * (Real.sqrt (B p p) * Real.sqrt (B q q)))
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1 / 16) (hu : 1 / 2 ≤ u) (hu' : 0 ≤ u') (hu'' : u' ≤ 2)
    (hc : 0 ≤ u * c) (hc₁ : u * c ≤ 1) (hg : 0 < g)
    (hgap : 2 * e₀ + g * W ≤ W * (u * c) - (1 - W) * u') :
    -(e₀ * W + 25 * e₀ ^ 2 / g) ≤ H U U - H a a := by
  have hu₀ : 0 < u := by linarith only [hu]
  -- the unit vector `N` along `a`
  have haa : 0 < B a a := by
    by_contra! h
    have h₀ : B a a = 0 := le_antisymm h (hB₀ a)
    have h₁ : B a e = 0 := by
      have := coreForm_sq_le hB hB₀ a e
      rw [h₀, zero_mul] at this
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))
    have e₁ : B (a - u • e) (a - u • e) = B a a - 2 * u * B a e + u ^ 2 * B e e := by
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hB e a]
      ring
    rw [e₁, h₀, h₁, he] at hρ
    have h₂ := pow_le_pow_left₀ (by norm_num) hu 2
    have h₃ := pow_le_pow_left₀ he₀ he₁ 2
    norm_num at h₂ h₃
    linarith only [hρ, h₂, h₃]
  let r := Real.sqrt (B a a)
  have hr : 0 < r := Real.sqrt_pos.mpr haa
  have hr₂ : r ^ 2 = 1 - W := by rw [Real.sq_sqrt haa.le, hWd]; ring
  let N := r⁻¹ • a
  have haN : a = r • N := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hNN : B N N = 1 := by
    have h₁ : B a a = r ^ 2 := by rw [hr₂, hWd]; ring
    change B (r⁻¹ • a) (r⁻¹ • a) = 1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h₁]
    field_simp
  -- the radial unit vector is close to the line of `N`
  let ν := B e N
  let e' := e - ν • N
  have hNe : B N e = ν := hB N e
  have hee : B e' e' = 1 - ν ^ 2 := by
    simp only [e', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he,
      hNN, hNe]
    change 1 - ν * ν - ν * (ν - ν * 1) = _
    ring
  have hν₀ : 0 ≤ 1 - ν ^ 2 := hee ▸ hB₀ e'
  have hν : 1 - ν ^ 2 ≤ (2 * e₀) ^ 2 := by
    have e₁ : B (a - u • e) (a - u • e) = u ^ 2 * (1 - ν ^ 2) + (r - u * ν) ^ 2 := by
      rw [haN]
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, he,
        hNN, hNe]
      change r * (r * 1 - u * ν) - u * (r * ν - u * 1) = _
      ring
    rw [e₁] at hρ
    have h₁ : (1 / 2) ^ 2 * (1 - ν ^ 2) ≤ u ^ 2 * (1 - ν ^ 2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hu 2) hν₀
    linarith only [hρ, h₁, sq_nonneg (r - u * ν)]
  have hν' : 1 - ν ^ 2 ≤ e₀ / 4 := by
    have h₁ := mul_le_mul_of_nonneg_left he₁ he₀
    linarith only [hν, h₁]
  -- the decomposition of `U`
  let z := B N U
  let Y := U - z • N
  have hNY : B N Y = 0 := by
    simp only [Y, map_sub, map_smul, smul_eq_mul, hNN]
    change z - z * 1 = 0
    ring
  have hUY : U = z • N + Y := (add_sub_cancel _ _).symm
  let m := B Y Y
  have hm₀ : 0 ≤ m := hB₀ Y
  have hzm : m = W * (1 - z ^ 2) := by
    have e₁ : B U U = z ^ 2 + m := by
      rw [hUY]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hNN,
        hNY, hB Y N]
      change z * (z * 1 + 0) + (z * 0 + m) = _
      ring
    have e₂ : B a U = r * z := by
      rw [haN]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      rfl
    rw [e₁, e₂, mul_pow, hr₂] at hU
    linarith only [hU]
  have hz₁ : 0 ≤ 1 - z ^ 2 := nonneg_of_mul_nonneg_right (hzm ▸ hm₀) hW
  let θ := 1 - z ^ 2
  have hθ₁ : θ ≤ 1 := sub_le_self _ (sq_nonneg z)
  have heY : B e Y ^ 2 ≤ (2 * e₀) ^ 2 * m := by
    have e₁ : B e Y = B e' Y := by
      simp only [e', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hNY]
      ring
    rw [e₁]
    refine (coreForm_sq_le hB hB₀ e' Y).trans ?_
    rw [hee]
    exact mul_le_mul_of_nonneg_right hν hm₀
  let y := Real.sqrt m
  have hy₀ : 0 ≤ y := Real.sqrt_nonneg m
  have hy₂ : y ^ 2 = m := Real.sq_sqrt hm₀
  have heY' : |B e Y| ≤ 2 * e₀ * y := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hy₂]
    exact heY
  -- the entries of the Hessian
  have hν₁ : |ν| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    linarith only [hν₀]
  have h₁₁ := hH N N
  have h₁₂ := hH N Y
  have h₂₂ := hH Y Y
  rw [hNN, Real.sqrt_one] at h₁₁ h₁₂
  rw [hNY] at h₁₂
  have hNN₁ : H N N ≤ u' + 2 * e₀ := by
    have h₁ := (abs_le.mp h₁₁).2
    have h₂ : u' * (ν * ν) ≤ u' * 1 := mul_le_mul_of_nonneg_left (by linarith only [hν₀]) hu'
    have h₃ : u * c * (1 - ν * ν) ≤ 1 * (e₀ / 4) :=
      mul_le_mul hc₁ (by linarith only [hν']) (by linarith only [hν₀]) zero_le_one
    change H N N - (u' * (ν * ν) + u * c * (1 - ν * ν)) ≤ _ at h₁
    linarith only [h₁, h₂, h₃, he₀]
  have hNN₀ : -e₀ ≤ H N N := by
    have h₁ := (abs_le.mp h₁₁).1
    have h₂ : 0 ≤ u' * (ν * ν) := mul_nonneg hu' (mul_self_nonneg ν)
    have h₃ : 0 ≤ u * c * (1 - ν * ν) := mul_nonneg hc (by linarith only [hν₀])
    change _ ≤ H N N - (u' * (ν * ν) + u * c * (1 - ν * ν)) at h₁
    linarith only [h₁, h₂, h₃]
  have hNY₁ : |H N Y| ≤ 5 * e₀ * y := by
    have h₁ : |u' * (ν * B e Y) + u * c * (0 - ν * B e Y)| ≤ 2 * (2 * e₀ * y) := by
      have e₁ : u' * (ν * B e Y) + u * c * (0 - ν * B e Y) = (u' - u * c) * (ν * B e Y) := by ring
      rw [e₁, abs_mul, abs_mul]
      refine mul_le_mul (abs_le.mpr ⟨by linarith only [hu', hc₁], by linarith only [hu'', hc]⟩) ?_
        (by positivity) zero_le_two
      calc |ν| * |B e Y| ≤ 1 * (2 * e₀ * y) := mul_le_mul hν₁ heY' (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h₂ : |H N Y - (u' * (ν * B e Y) + u * c * (0 - ν * B e Y))| ≤ e₀ * (1 * y) := h₁₂
    have h₃ := abs_sub_abs_le_abs_sub (H N Y) (u' * (ν * B e Y) + u * c * (0 - ν * B e Y))
    linarith only [h₁, h₂, h₃]
  have hYY₁ : (u * c - 2 * e₀) * m ≤ H Y Y := by
    have h₁ := (abs_le.mp h₂₂).1
    have h₂ : u' * (B e Y * B e Y) + u * c * (m - B e Y * B e Y) ≥ u * c * m - (2 * e₀) ^ 2 * m := by
      have h₃ : 0 ≤ u' * B e Y ^ 2 := mul_nonneg hu' (sq_nonneg _)
      have h₄ : u * c * B e Y ^ 2 ≤ 1 * ((2 * e₀) ^ 2 * m) :=
        mul_le_mul hc₁ heY (sq_nonneg _) zero_le_one
      linarith only [h₃, h₄]
    have h₃ : (2 * e₀) ^ 2 * m ≤ e₀ * m := by
      have h₄ := mul_le_mul_of_nonneg_left he₁ he₀
      exact mul_le_mul_of_nonneg_right (by linarith only [h₄, he₀]) hm₀
    change -(e₀ * (y * y)) ≤ H Y Y - (u' * (B e Y * B e Y) + u * c * (m - B e Y * B e Y)) at h₁
    have h₄ : e₀ * (y * y) = e₀ * m := by rw [← hy₂]; ring
    linarith only [h₁, h₂, h₃, h₄]
  -- the conclusion
  have hdiff : H U U - H a a = H N N * (W - θ) + 2 * (z * H N Y) + H Y Y := by
    have e₁ : H U U = z ^ 2 * H N N + 2 * (z * H N Y) + H Y Y := by
      rw [hUY]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hHs Y N]
      ring
    have e₂ : H a a = r ^ 2 * H N N := by
      rw [haN]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [e₁, e₂, hr₂]
    change _ = H N N * (W - (1 - z ^ 2)) + _ + _
    ring
  have hz' : |z * H N Y| ≤ 5 * e₀ * y := by
    rw [abs_mul]
    calc |z| * |H N Y| ≤ 1 * (5 * e₀ * y) := by
          refine mul_le_mul ?_ hNY₁ (abs_nonneg _) zero_le_one
          rw [← sq_le_one_iff_abs_le_one]
          linarith only [hz₁]
      _ = _ := one_mul _
  have hθ₀ : 0 ≤ θ := hz₁
  have hW₁ : 0 ≤ 1 - W := hr₂ ▸ sq_nonneg r
  have hradial : -(e₀ * W) - θ * ((1 - W) * (u' + 2 * e₀)) ≤ H N N * (W - θ) := by
    have h₁ : -e₀ * (W * (1 - θ)) ≤ H N N * (W * (1 - θ)) :=
      mul_le_mul_of_nonneg_right hNN₀ (mul_nonneg hW.le (sub_nonneg.mpr hθ₁))
    have h₂ : θ * (1 - W) * H N N ≤ θ * (1 - W) * (u' + 2 * e₀) :=
      mul_le_mul_of_nonneg_left hNN₁ (mul_nonneg hθ₀ hW₁)
    have h₃ : 0 ≤ e₀ * (W * θ) := by positivity
    linarith only [h₁, h₂, h₃]
  have hyθ : W * θ = y ^ 2 := by rw [hy₂, hzm]
  have hang : θ * (2 * e₀ + g * W) ≤ θ * (W * (u * c) - (1 - W) * u') :=
    mul_le_mul_of_nonneg_left hgap hθ₀
  have hYY₂ : (u * c - 2 * e₀) * (W * θ) ≤ H Y Y := by rw [hyθ, hy₂]; exact hYY₁
  have hsq : -(25 * e₀ ^ 2 / g) ≤ g * y ^ 2 - 10 * e₀ * y := by
    have h₁ : 0 ≤ g * (y - 5 * e₀ / g) ^ 2 := by positivity
    have e₁ : g * (y - 5 * e₀ / g) ^ 2 = g * y ^ 2 - 10 * e₀ * y + 25 * e₀ ^ 2 / g := by
      field_simp
      ring
    linarith only [h₁, e₁]
  have hz₂ := (abs_le.mp hz').1
  rw [← hyθ] at hsq
  rw [hdiff]
  linarith only [hradial, hang, hYY₂, hsq, hz₂]

/-- **The core form near the center**: `W` is bounded below there, and the loss is linear in `e₀`. -/
theorem core_form_lower_center (hB : ∀ p q, B p q = B q p) (hB₀ : ∀ p, 0 ≤ B p p)
    (he : B e e = 1) (hρ : B (a - u • e) (a - u • e) ≤ e₀ ^ 2)
    (hWd : W = 1 - B a a) (hW : 0 < W) (hU : B U U - B a U ^ 2 = W)
    (hH : ∀ p q, |H p q - (u' * (B e p * B e q) + u * c * (B p q - B e p * B e q))| ≤
      e₀ * (Real.sqrt (B p p) * Real.sqrt (B q q)))
    (he₀ : 0 ≤ e₀) (he₁ : e₀ ≤ 1 / 16) (hu₀ : 0 ≤ u) (hu : u ≤ 1 / 2) (hu' : 0 ≤ u') (hu'' : u' ≤ 2)
    (hc : 0 ≤ u * c) (hc₁ : u * c ≤ 1) (hgap : u ^ 2 * u' ≤ (1 - u ^ 2) * (u * c)) :
    -(40 * e₀) ≤ H U U - H a a ∧ 1 / 2 ≤ W := by
  let ρ := a - u • e
  have haρ : a = u • e + ρ := (add_sub_cancel _ _).symm
  let s := 1 - u ^ 2
  have hu₂ : u ^ 2 ≤ 1 / 4 := by
    have := pow_le_pow_left₀ hu₀ hu 2
    linarith only [this]
  have he₂ : e₀ ^ 2 ≤ e₀ / 16 := by
    have := mul_le_mul_of_nonneg_left he₁ he₀
    linarith only [this]
  -- the pairings of the small differential
  have hUU₁ : B U U ≤ 1 := by
    have h₁ := coreForm_sq_le hB hB₀ a U
    have e₁ : B a a = 1 - W := by rw [hWd]; ring
    rw [e₁] at h₁
    have h₂ : W * B U U ≤ W * 1 := by linarith only [h₁, hU]
    exact le_of_mul_le_mul_left h₂ hW
  have hρe : |B ρ e| ≤ e₀ := abs_form_le hB hB₀ he₀ hρ he.le
  have hρU : |B ρ U| ≤ e₀ := abs_form_le hB hB₀ he₀ hρ hUU₁
  have hBaa : B a a = u ^ 2 + 2 * u * B ρ e + B ρ ρ := by
    rw [haρ]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, he, hB e ρ]
    ring
  have hρρ : B ρ ρ ≤ e₀ ^ 2 := hρ
  have hρρ₀ := hB₀ ρ
  obtain ⟨hρe₁, hρe₂⟩ := abs_le.mp hρe
  obtain ⟨hρU₁, hρU₂⟩ := abs_le.mp hρU
  have huρ : |u * B ρ e| ≤ e₀ / 2 := by
    rw [abs_mul, abs_of_nonneg hu₀]
    calc u * |B ρ e| ≤ 1 / 2 * e₀ := mul_le_mul hu hρe (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  obtain ⟨huρ₁, huρ₂⟩ := abs_le.mp huρ
  have hWs : |W - s| ≤ 2 * e₀ := by
    have e₁ : W - s = -(2 * (u * B ρ e) + B ρ ρ) := by
      rw [hWd, hBaa]
      change 1 - _ - (1 - u ^ 2) = _
      ring
    rw [e₁, abs_neg]
    exact abs_le.mpr ⟨by linarith only [huρ₁, hρρ₀, he₀], by linarith only [huρ₂, hρρ, he₂, he₀]⟩
  obtain ⟨hWs₁, hWs₂⟩ := abs_le.mp hWs
  -- the decomposition of `U` along the radial direction
  let z := B e U
  let m := B U U - z ^ 2
  have hz₁ : z ^ 2 ≤ B U U := by
    have := coreForm_sq_le hB hB₀ e U
    rwa [he, one_mul] at this
  have hm₀ : 0 ≤ m := sub_nonneg.mpr hz₁
  have hz₂ : |z| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    exact hz₁.trans hUU₁
  have hzρ : |u * (z * B ρ U)| ≤ e₀ / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hu₀]
    calc u * (|z| * |B ρ U|) ≤ 1 / 2 * (1 * e₀) := by gcongr
      _ = _ := by ring
  obtain ⟨hzρ₁, hzρ₂⟩ := abs_le.mp hzρ
  have hρU₃ : B ρ U ^ 2 ≤ e₀ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hρU 2
  have hBaU : B a U = u * z + B ρ U := by
    rw [haρ]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  let δ := s * z ^ 2 + m - s
  have hδ : |δ| ≤ 4 * e₀ := by
    have e₁ : δ = (W - s) + 2 * (u * (z * B ρ U)) + B ρ U ^ 2 := by
      rw [← hU, hBaU]
      change (1 - u ^ 2) * z ^ 2 + (B U U - z ^ 2) - s = _
      ring
    rw [e₁]
    exact abs_le.mpr ⟨by linarith only [hWs₁, hzρ₁, sq_nonneg (B ρ U), he₀],
      by linarith only [hWs₂, hzρ₂, hρU₃, he₂, he₀]⟩
  obtain ⟨hδ₁, hδ₂⟩ := abs_le.mp hδ
  -- the two values of the Hessian
  have hsqrt (p : V) (hp : B p p ≤ 1) : Real.sqrt (B p p) * Real.sqrt (B p p) ≤ 1 := by
    rw [Real.mul_self_sqrt (hB₀ p)]
    exact hp
  have hUU : u' * z ^ 2 + u * c * m - e₀ ≤ H U U := by
    have h₁ := (abs_le.mp (hH U U)).1
    have h₂ := mul_le_mul_of_nonneg_left (hsqrt U hUU₁) he₀
    change _ ≤ H U U - (u' * (z * z) + u * c * (B U U - z * z)) at h₁
    change u' * z ^ 2 + u * c * (B U U - z ^ 2) - e₀ ≤ _
    linarith only [h₁, h₂]
  have hBea : B e a = u + B ρ e := by
    rw [haρ]
    simp only [map_add, map_smul, smul_eq_mul, he, hB e ρ]
    ring
  have haa : H a a ≤ u' * u ^ 2 + 5 * e₀ := by
    have h₁ := (abs_le.mp (hH a a)).2
    have hWa : B a a ≤ 1 := by linarith only [hWd, hW]
    have h₂ := mul_le_mul_of_nonneg_left (hsqrt a hWa) he₀
    have hee : B ρ e ^ 2 ≤ e₀ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hρe 2
    have h₃ : u' * (2 * (u * B ρ e) + B ρ e ^ 2) ≤ 2 * (e₀ + e₀ / 16) := by
      refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ e₀ + e₀ / 16) hu').trans
        (mul_le_mul_of_nonneg_right hu'' (by positivity))
      linarith only [huρ₂, hee, he₂]
    have h₄ : u * c * (B a a - B e a * B e a) ≤ 1 * (e₀ / 16) := by
      have e₁ : B a a - B e a * B e a = B ρ ρ - B ρ e ^ 2 := by rw [hBaa, hBea]; ring
      have h₅ := coreForm_sq_le hB hB₀ ρ e
      rw [he, mul_one] at h₅
      rw [e₁]
      exact mul_le_mul hc₁ (by linarith only [hρρ, he₂, sq_nonneg (B ρ e)])
        (sub_nonneg.mpr h₅) zero_le_one
    have e₂ : u' * (B e a * B e a) = u' * u ^ 2 + u' * (2 * (u * B ρ e) + B ρ e ^ 2) := by
      rw [hBea]
      ring
    rw [e₂] at h₁
    linarith only [h₁, h₂, h₃, h₄, he₀]
  -- the exact combination
  have hs : 3 / 4 ≤ s := by
    change 3 / 4 ≤ 1 - u ^ 2
    linarith only [hu₂]
  have hs₁ : s ≤ 1 := sub_le_self _ (sq_nonneg u)
  have hms : m ≤ s + 4 * e₀ := by
    have h₁ : 0 ≤ s * z ^ 2 := by positivity
    have h₂ : m = s + δ - s * z ^ 2 := by
      change m = s + (s * z ^ 2 + m - s) - s * z ^ 2
      ring
    linarith only [h₁, h₂, hδ₂]
  have hkey : -(16 * e₀) ≤ s * (u' * z ^ 2 + u * c * m - u' * u ^ 2) := by
    have e₁ : s * (u' * z ^ 2 + u * c * m - u' * u ^ 2) =
        u' * s * (s - m) + m * (s * (u * c) - u ^ 2 * u') + u' * δ := by
      change (1 - u ^ 2) * (u' * z ^ 2 + u * c * m - u' * u ^ 2) =
        u' * (1 - u ^ 2) * ((1 - u ^ 2) - m) + m * ((1 - u ^ 2) * (u * c) - u ^ 2 * u') +
          u' * ((1 - u ^ 2) * z ^ 2 + m - (1 - u ^ 2))
      ring
    have h₁ : 0 ≤ m * (s * (u * c) - u ^ 2 * u') := mul_nonneg hm₀ (sub_nonneg.mpr hgap)
    have h₂ : u' * s * (m - s) ≤ 2 * (4 * e₀) := by
      have h₃ : u' * s ≤ 2 := by
        calc u' * s ≤ 2 * 1 := mul_le_mul hu'' hs₁ (by positivity) zero_le_two
          _ = 2 := mul_one 2
      calc u' * s * (m - s) ≤ u' * s * (4 * e₀) :=
            mul_le_mul_of_nonneg_left (by linarith only [hms]) (by positivity)
        _ ≤ 2 * (4 * e₀) := mul_le_mul_of_nonneg_right h₃ (by positivity)
    have h₃ : |u' * δ| ≤ 2 * (4 * e₀) := by
      rw [abs_mul, abs_of_nonneg hu']
      exact mul_le_mul hu'' hδ (abs_nonneg _) zero_le_two
    have h₄ := (abs_le.mp h₃).1
    rw [e₁]
    linarith only [h₁, h₂, h₄]
  have hdiff : -(22 * e₀) ≤ u' * z ^ 2 + u * c * m - u' * u ^ 2 := by
    by_contra! h
    have h₁ : s * (u' * z ^ 2 + u * c * m - u' * u ^ 2) ≤
        3 / 4 * (u' * z ^ 2 + u * c * m - u' * u ^ 2) :=
      mul_le_mul_of_nonpos_right hs (by linarith only [h, he₀])
    linarith only [h, h₁, hkey, he₀]
  exact ⟨by linarith only [hUU, haa, hdiff, he₀], by linarith only [hWs₁, hs, he₁]⟩

end NLW
