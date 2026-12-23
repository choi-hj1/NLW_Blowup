module

public import NLW.Acoustic.VanishCloseRayGeomRateOuter
public import NLW.Acoustic.VanishCloseRayGeomOuterCoeff

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The expansion rate near a null direction

The estimate (7.33) for the terms of (7.14). Let `n` be the outer cosine and `X = (1 ∓ n) / α`. The
angular momentum satisfies `C |η|² = (1 - n²) k²`, hence `|η| / k` is at most a constant times `√(α
X)`. The rate differs from `2 b_r + b_a` by a constant times `X + √X`, up to `O(α)`. The coefficient
bounds are those of `RayOuterCoeff`; the constant `B` may depend polynomially on the interface `K`.

* `PacketRayJet.angular_le`: the size of the angular momentum.
* `PacketRayJet.abs_rate_sub_le`: the bound.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace NLW

variable {j : PacketRayJet Space} {α Λ B κ C ba Ca : ℝ} {Ua : Space} {p : ℝ × Space}

/-- The normalized angular momentum: `|η|² / k² ≤ 24 C (1 - s n)` for `s = ± 1`, and the bound by the
constant `B`. -/
theorem PacketRayJet.angular_le (hj : RayOuterCoeff α Λ B κ (1 / (12 * C)) j) (hB : 0 < B)
    (hC : 0 < C) (hk : 0 < j.magnitude α p) {s : ℝ} (hs : s ^ 2 = 1) :
    let n := j.cosine α p
    n ^ 2 ≤ 1 ∧ 0 ≤ 1 - s * n ∧ 1 - n ^ 2 ≤ 2 * (1 - s * n) ∧
      j.C * (‖p.2‖ / j.magnitude α p) ^ 2 = 1 - n ^ 2 ∧
      (‖p.2‖ / j.magnitude α p) ^ 2 ≤ 24 * C * (1 - s * n) ∧
      (‖p.2‖ / j.magnitude α p) ^ 2 ≤ B := by
  intro n
  set k := j.magnitude α p with hkdef
  have hCg : 1 / (12 * C) ≤ j.C := by
    refine le_trans ?_ hj.growth
    exact le_mul_of_one_le_right (by positivity) (by linarith only [le_max_right κ 0])
  have hCp : 0 < j.C := (by positivity : (0 : ℝ) < 1 / (12 * C)).trans_le hCg
  have hk₂ : k ^ 2 = rayFiberRho α j.b j.U p ^ 2 + j.C * ‖p.2‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hnk : rayFiberRho α j.b j.U p = n * k := (div_mul_cancel₀ _ hk.ne').symm
  have he : j.C * (‖p.2‖ / k) ^ 2 = 1 - n ^ 2 := by
    rw [hnk] at hk₂
    field_simp
    linear_combination -hk₂
  have hn : n ^ 2 ≤ 1 := by
    have : 0 ≤ j.C * (‖p.2‖ / k) ^ 2 := by positivity
    linarith only [this, he]
  have hsn : (s * n) ^ 2 ≤ 1 := by rw [mul_pow, hs, one_mul]; exact hn
  have hsn₁ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp hsn)
  have h₁ : 1 - n ^ 2 ≤ 2 * (1 - s * n) := by
    have e : 1 - n ^ 2 = (1 - s * n) * (1 + s * n) := by linear_combination n ^ 2 * hs
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hsn₁.2]) (by linarith only [hsn₁.2])
  refine ⟨hn, by linarith only [hsn₁.2], h₁, he, ?_, ?_⟩
  · have h₂ := mul_le_mul_of_nonneg_right hCg (sq_nonneg (‖p.2‖ / k))
    rw [he, one_div_mul_eq_div, div_le_iff₀ (by positivity)] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 12 * C by positivity)
    linarith only [h₂, h₃]
  · have h₂ := mul_le_mul_of_nonneg_right hj.C_lower (sq_nonneg (‖p.2‖ / k))
    rw [he, one_div_mul_eq_div, div_le_iff₀ hB] at h₂
    have h₃ : (1 - n ^ 2) * B ≤ 1 * B :=
      mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg n]) hB.le
    linarith only [h₂, h₃]

/-- **The terms of (7.14) near a null direction** (for (7.33)): with `X = (1 - s n) / α` for `s = ±
1`, the rate differs from `2 b_r + b_a` by at most `100 C B X + 20 C B √X + 6 B² α`. -/
theorem PacketRayJet.abs_rate_sub_le (hj : RayOuterCoeff α Λ B κ (1 / (12 * C)) j) (hα : 0 < α)
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hsmall : 16 * (α * B ^ 3) ≤ 1)
    (hCr : |j.Cr| ≤ B / α) (hba : |ba| ≤ B * α) (hCa : |Ca| ≤ B) (hUa : ‖Ua‖ ≤ B)
    (hk : 0 < j.magnitude α p) {s : ℝ} (hs : s ^ 2 = 1) :
    let X := (1 - s * j.cosine α p) / α
    |j.rate α p ba Ca Ua / j.magnitude α p ^ 2 - (2 * j.br + ba)| ≤
      100 * C * B * X + 20 * C * B * √X + 6 * B ^ 2 * α := by
  intro X
  have hB₀ : 0 < B := one_pos.trans_le hB
  have hC₀ : 0 < C := one_pos.trans_le hC
  obtain ⟨hn, hX₀, hnX, -, he₁, he₂⟩ := j.angular_le hj hB₀ hC₀ hk hs
  set n := j.cosine α p
  set k := j.magnitude α p with hkdef
  set E := ‖p.2‖ / k with hE
  have hE₀ : 0 ≤ E := by positivity
  let sa := √α
  have hsa : 0 < sa := Real.sqrt_pos.mpr hα
  have hsa₂ : sa * sa = α := Real.mul_self_sqrt hα.le
  have hαX : 1 - s * n = α * X := (mul_div_cancel₀ _ hα.ne').symm
  have hXn : 0 ≤ X := div_nonneg hX₀ hα.le
  rw [hαX] at he₁ hnX
  -- powers of `B`
  have hB₂ : B ≤ B ^ 2 := le_self_pow₀ hB two_ne_zero
  have hB₃ : B ^ 2 ≤ B ^ 3 := pow_le_pow_right₀ hB (by norm_num)
  have hα₂ : 16 * (α * B ^ 2) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hB₃ hα.le
    linarith only [this, hsmall]
  have hα₁ : 16 * (α * B) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hB₂ hα.le
    linarith only [this, hα₂]
  have hα₀ : 16 * α ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hB hα.le
    linarith only [this, hα₁]
  have hsaBE : sa * (B * E) ≤ 1 / 4 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    calc (sa * (B * E)) ^ 2 = sa * sa * B ^ 2 * E ^ 2 := by ring
      _ ≤ α * B ^ 2 * B := by rw [hsa₂]; gcongr
      _ ≤ (1 / 4) ^ 2 := by linarith only [hsmall]
  -- the normalized momenta
  let t := p.1 / k
  let e := k⁻¹ • p.2
  have hen : ‖e‖ = E := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hk.le, hE, div_eq_inv_mul]
  have hρ : (2 - j.b) * t - sa * ⟪j.U, e⟫_ℝ = n := by
    change _ = rayFiberRho α j.b j.U p / k
    rw [rayFiberRho_apply, real_inner_smul_right]
    change (2 - j.b) * (p.1 / k) - sa * (k⁻¹ * _) = ((2 - j.b) * p.1 - sa * _) / k
    field_simp
  have hrate : j.rate α p ba Ca Ua / k ^ 2 =
      n * (2 * (j.br * t + sa * ⟪j.Ur, e⟫_ℝ) + (ba * t + sa * ⟪Ua, e⟫_ℝ)) +
        j.C / sa * (⟪j.byy, e⟫_ℝ * t + sa * ⟪j.Uy e, e⟫_ℝ) -
          E ^ 2 / 2 * (Ca + j.b * j.Cr + ⟪j.Cy, j.U⟫_ℝ) := by
    have hnk : rayFiberRho α j.b j.U p = n * k := (div_mul_cancel₀ _ hk.ne').symm
    rw [PacketRayJet.rate, hnk]
    simp only [e, t, map_smul, real_inner_smul_left, real_inner_smul_right, hE]
    change (n * k * (2 * (j.br * p.1 + sa * _) + (ba * p.1 + sa * _)) + j.C / sa * (_ + sa * _) -
      _) / k ^ 2 = _
    field_simp
  have hb₁ := hj.b_le
  have hUe : |sa * ⟪j.U, e⟫_ℝ| ≤ sa * (B * E) := by
    rw [abs_mul, abs_of_pos hsa]
    gcongr
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hen]
    exact mul_le_mul_of_nonneg_right hj.U_le hE₀
  have hn₁ : |n| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp hn
  have h2b : 1 / 2 ≤ 2 - j.b := by linarith only [hb₁]
  have ht : |t| ≤ 5 / 2 := by
    have h₁ : (2 - j.b) * t = n + sa * ⟪j.U, e⟫_ℝ := by linear_combination hρ
    have h₂ : (2 - j.b) * |t| ≤ 5 / 4 := by
      rw [← abs_of_nonneg (by linarith only [h2b] : 0 ≤ 2 - j.b), ← abs_mul, h₁]
      refine (abs_add_le _ _).trans ?_
      linarith only [hn₁, hUe, hsaBE]
    have h₃ := mul_le_mul_of_nonneg_right h2b (abs_nonneg t)
    linarith only [h₂, h₃]
  -- the leading term
  have hnt : |n * t - 1| ≤ 4 * (α * X) + 2 * (B * α) + 2 * (sa * (B * E)) := by
    have h₁ : (2 - j.b) * (n * t - 1) = -(1 - n ^ 2) + (j.b - 1) + n * (sa * ⟪j.U, e⟫_ℝ) := by
      linear_combination n * hρ
    have h₂ : (2 - j.b) * |n * t - 1| ≤ 2 * (α * X) + B * α + sa * (B * E) := by
      rw [← abs_of_nonneg (by linarith only [h2b] : 0 ≤ 2 - j.b), ← abs_mul, h₁]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ hj.b_sub)) ?_)
      · rw [abs_neg, abs_of_nonneg (by linarith only [hn])]
        exact hnX
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hn₁).trans hUe
    have h₃ := mul_le_mul_of_nonneg_right h2b (abs_nonneg (n * t - 1))
    linarith only [h₂, h₃]
  have hβ : |2 * j.br + ba| ≤ 3 * B := by
    have h₁ := abs_add_le (2 * j.br) ba
    rw [abs_mul, abs_two] at h₁
    linarith only [h₁, hj.br_le, hba, hα₁, hB]
  have T₁ : |(2 * j.br + ba) * (n * t - 1)| ≤
      3 * B * (4 * (α * X) + 2 * (B * α) + 2 * (sa * (B * E))) := by
    rw [abs_mul]
    gcongr
  have T₂ : |n * (sa * ⟪(2 : ℝ) • j.Ur + Ua, e⟫_ℝ)| ≤ 3 * B * (E / sa) := by
    rw [abs_mul, abs_mul, abs_of_pos hsa]
    have h₁ : ‖(2 : ℝ) • j.Ur + Ua‖ ≤ 3 * B / α := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      have h₂ : B ≤ B / α := le_div_self hB₀.le hα (by linarith only [hα₀])
      have e₁ : 3 * B / α = 2 * (B / α) + B / α := by ring
      linarith only [hj.Ur_le, hUa, h₂, e₁]
    calc |n| * (sa * |⟪(2 : ℝ) • j.Ur + Ua, e⟫_ℝ|) ≤ 1 * (sa * (3 * B / α * E)) := by
          gcongr
          refine (abs_real_inner_le_norm _ _).trans ?_
          rw [hen]
          gcongr
      _ = 3 * B * (E / sa) := by
        rw [← hsa₂]
        field_simp
  have T₃ : |j.C / sa * (⟪j.byy, e⟫_ℝ * t)| ≤ 5 / 2 * B ^ 2 * (sa * E) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by
      have := (by positivity : 0 < 1 / B).trans_le hj.C_lower
      positivity : 0 ≤ j.C / sa)]
    have h₁ : |⟪j.byy, e⟫_ℝ| ≤ B * α * E := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hen]
      exact mul_le_mul_of_nonneg_right hj.byy_le hE₀
    calc j.C / sa * (|⟪j.byy, e⟫_ℝ| * |t|) ≤ B / sa * (B * α * E * (5 / 2)) := by
          gcongr
          exact hj.C_upper
      _ = _ := by
        rw [← hsa₂]
        field_simp
  have T₄ : |j.C / sa * (sa * ⟪j.Uy e, e⟫_ℝ)| ≤ B ^ 2 * E ^ 2 := by
    have e₁ : j.C / sa * (sa * ⟪j.Uy e, e⟫_ℝ) = j.C * ⟪j.Uy e, e⟫_ℝ := by field_simp
    have hCp : 0 ≤ j.C := (by positivity : 0 ≤ 1 / B).trans hj.C_lower
    rw [e₁, abs_mul, abs_of_nonneg hCp]
    have h₁ : |⟪j.Uy e, e⟫_ℝ| ≤ B * E * E := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hen]
      gcongr
      exact (j.Uy.le_opNorm e).trans (by rw [hen]; gcongr; exact hj.Uy_le)
    calc j.C * |⟪j.Uy e, e⟫_ℝ| ≤ B * (B * E * E) := by
          gcongr
          exact hj.C_upper
      _ = _ := by ring
  have T₅ : |E ^ 2 / 2 * (Ca + j.b * j.Cr + ⟪j.Cy, j.U⟫_ℝ)| ≤ 2 * (E ^ 2 * (B / α)) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have h₁ : |j.b * j.Cr| ≤ 3 / 2 * (B / α) := by
      rw [abs_mul]
      gcongr
      have := (abs_le.mp hj.b_sub).1
      exact abs_le.mpr ⟨by linarith only [this, hα₁], hb₁⟩
    have h₂ : |⟪j.Cy, j.U⟫_ℝ| ≤ B * B := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      gcongr
      · exact hj.Cy_le.trans (div_le_self hB₀.le hΛ)
      · exact hj.U_le
    have h₃ : B + B * B ≤ B / α := by
      rw [le_div_iff₀ hα]
      have := mul_le_mul_of_nonneg_right hα₁ hB₀.le
      linarith only [this, hα₀, mul_le_mul_of_nonneg_right hα₀ hB₀.le, hB₀]
    have h₄ := abs_add_le (Ca + j.b * j.Cr) ⟪j.Cy, j.U⟫_ℝ
    have h₅ := abs_add_le Ca (j.b * j.Cr)
    have h₆ : 0 ≤ B / α := by positivity
    calc E ^ 2 / 2 * |Ca + j.b * j.Cr + ⟪j.Cy, j.U⟫_ℝ| ≤ E ^ 2 / 2 * (4 * (B / α)) := by
          gcongr
          linarith only [h₁, h₂, h₃, h₄, h₅, hCa, h₆]
      _ = _ := by ring
  -- the size of the angular momentum in terms of `X`
  have hEsq : E ^ 2 ≤ α * (24 * C * X) := by linarith only [he₁]
  have hEs : E ≤ sa * (5 * C * √X) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h₁ : √X * √X = X := Real.mul_self_sqrt hXn
    have h₂ : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
    calc E ^ 2 ≤ α * (24 * C * X) := hEsq
      _ ≤ α * (25 * C ^ 2 * X) := by
        gcongr
        linarith only [h₂, hC₀, sq_nonneg C]
      _ = sa * sa * (25 * C ^ 2 * (√X * √X)) := by rw [h₁, hsa₂]
      _ = (sa * (5 * C * √X)) ^ 2 := by ring
  have hsq : 0 ≤ √X := Real.sqrt_nonneg X
  have E₁ : E / sa ≤ 5 * C * √X := by
    rw [div_le_iff₀ hsa]
    linarith only [hEs]
  have E₂ : sa * E ≤ α * (5 * C * √X) := by
    have := mul_le_mul_of_nonneg_left hEs hsa.le
    rw [← hsa₂]
    linarith only [this]
  have E₃ : E ^ 2 * (B / α) ≤ 24 * C * B * X := by
    calc E ^ 2 * (B / α) ≤ α * (24 * C * X) * (B / α) := by gcongr
      _ = _ := by field_simp
  have hdiff : j.rate α p ba Ca Ua / k ^ 2 - (2 * j.br + ba) =
      (2 * j.br + ba) * (n * t - 1) + n * (sa * ⟪(2 : ℝ) • j.Ur + Ua, e⟫_ℝ) +
        j.C / sa * (⟪j.byy, e⟫_ℝ * t) + j.C / sa * (sa * ⟪j.Uy e, e⟫_ℝ) -
          E ^ 2 / 2 * (Ca + j.b * j.Cr + ⟪j.Cy, j.U⟫_ℝ) := by
    rw [hrate, inner_add_left, real_inner_smul_left]
    ring
  rw [hdiff]
  refine (abs_sub _ _).trans ?_
  have S₁ := abs_add_le ((2 * j.br + ba) * (n * t - 1) + n * (sa * ⟪(2 : ℝ) • j.Ur + Ua, e⟫_ℝ) +
        j.C / sa * (⟪j.byy, e⟫_ℝ * t)) (j.C / sa * (sa * ⟪j.Uy e, e⟫_ℝ))
  have S₂ := abs_add_le ((2 * j.br + ba) * (n * t - 1) + n * (sa * ⟪(2 : ℝ) • j.Ur + Ua, e⟫_ℝ))
        (j.C / sa * (⟪j.byy, e⟫_ℝ * t))
  have S₃ := abs_add_le ((2 * j.br + ba) * (n * t - 1)) (n * (sa * ⟪(2 : ℝ) • j.Ur + Ua, e⟫_ℝ))
  -- the collected terms
  have hCX : 0 ≤ C * X := by positivity
  have hCs : 0 ≤ C * √X := by positivity
  have F₁ : B * (α * X) ≤ C * B * X := by
    have h₁ : α * X ≤ C * X := by gcongr; linarith only [hα₀, hC]
    have := mul_le_mul_of_nonneg_left h₁ hB₀.le
    linarith only [this]
  have F₂ : B ^ 2 * E ^ 2 ≤ 2 * (C * B * X) := by
    calc B ^ 2 * E ^ 2 ≤ B ^ 2 * (α * (24 * C * X)) := by gcongr
      _ = 24 * (α * B) * (C * B * X) := by ring
      _ ≤ 2 * (C * B * X) := by
        gcongr
        linarith only [hα₁]
  have F₃ : B ^ 2 * (sa * E) ≤ 1 / 3 * (C * B * √X) := by
    calc B ^ 2 * (sa * E) ≤ B ^ 2 * (α * (5 * C * √X)) := by gcongr
      _ = 5 * (α * B) * (C * B * √X) := by ring
      _ ≤ 1 / 3 * (C * B * √X) := by
        gcongr
        linarith only [hα₁]
  have F₄ : B * (E / sa) ≤ 5 * (C * B * √X) := by
    calc B * (E / sa) ≤ B * (5 * C * √X) := by gcongr
      _ = _ := by ring
  have F₅ : 0 ≤ C * B * X := by positivity
  have F₆ : 0 ≤ C * B * √X := by positivity
  linarith only [S₁, S₂, S₃, T₁, T₂, T₃, T₄, T₅, E₃, F₁, F₂, F₃, F₄, F₅, F₆]

end NLW
