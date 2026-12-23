module

public import NLW.Acoustic.VanishCloseSlopeOuterRate
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The magnitude and the cosine near a direction copy

Lemma 7.5 for class (ii) with small `k`. There the control is `v = -1 + O(α)`, and the terms of size
`1 / α` in the derivative of `1 + n` carry the factor `(1 + n)²`, as in (7.21): `d(1 + n)/dt ≥ -P²
(1 + n)² / α - 8 P³ / √α`.

* `outer_magnitude_deriv_le`: `|k'| ≤ 11 P³ k / α`.
* `outer_cosine_deriv_ge`: the lower bound of `n'` for controls close to `-1`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace NLW

/-- The coefficients and momenta of (7.10) along a ray at the time `t`: values and derivatives, with
the bounds of (7.18), (7.12) and (7.13). Here `S = ⟨U, η⟩`, `N = |η|²`, `ρ = (2 - b) τ - √α S` and
`k² = ρ² + C N`. -/
structure RayOuterRates (α P v : ℝ) (b C τ S N : ℝ → ℝ) (t : ℝ) (Cr b' S' N' x e : ℝ) : Prop where
  b_nonneg : 0 ≤ b t
  b_le : b t ≤ 3 / 2
  b_sub : |b t - 1| ≤ P * α
  C_lower : 1 / P ≤ C t
  C_upper : C t ≤ P
  Cr_le : |Cr| ≤ P / α
  pos : 0 < ((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t
  nonneg : 0 ≤ N t
  deriv_b : HasDerivAt b b' t
  deriv_C : HasDerivAt C (Cr * ((2 - b t) * (((2 - b t) * τ t - √α * S t) /
    √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t)) - v * b t) + e) t
  deriv_τ : HasDerivAt τ (-(Cr * N t) /
    (2 * √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t)) + x) t
  deriv_S : HasDerivAt S S' t
  deriv_N : HasDerivAt N N' t
  b'_le : |b'| ≤ P
  e_le : |e| ≤ P / √α
  x_le : |x| ≤ P * √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t) / √α
  τ_le : |τ t| ≤ P * √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t)
  S'_le : |S'| ≤ P * √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t) / α
  N'_le : |N'| ≤ P * √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t) ^ 2 / √α

namespace RayOuterRates

variable {α P v : ℝ} {b C τ S N : ℝ → ℝ} {t Cr b' S' N' x e : ℝ}

/-- The cosine `ρ / k` lies in `[-1, 1]`, and `C N = (1 - n²) k²`. -/
theorem cosine_bounds (h : RayOuterRates α P v b C τ S N t Cr b' S' N' x e) (hP : 1 ≤ P) :
    let ρ := (2 - b t) * τ t - √α * S t
    let k := √(ρ ^ 2 + C t * N t)
    0 < k ∧ 0 < C t ∧ |ρ / k| ≤ 1 ∧ C t * N t = (1 - (ρ / k) ^ 2) * k ^ 2 := by
  intro ρ k
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hC₀ : 0 < C t := (one_div_pos.mpr hP₀).trans_le h.C_lower
  have hk₀ : 0 < k := Real.sqrt_pos.mpr h.pos
  have hk₂ : k ^ 2 = ρ ^ 2 + C t * N t := Real.sq_sqrt h.pos.le
  have hCN := mul_nonneg hC₀.le h.nonneg
  refine ⟨hk₀, hC₀, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hk₀, div_le_one hk₀]
    exact abs_le_of_sq_le_sq (by linarith only [hk₂, hCN]) hk₀.le
  · have hnk : ρ / k * k = ρ := div_mul_cancel₀ _ hk₀.ne'
    linear_combination (-1 : ℝ) * hk₂ + (ρ / k * k + ρ) * hnk

/-- The derivative of `ρ = (2 - b) τ - √α S`. -/
theorem hasDerivAt_rho (h : RayOuterRates α P v b C τ S N t Cr b' S' N' x e) :
    let k := √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t)
    HasDerivAt (fun s ↦ (2 - b s) * τ s - √α * S s)
      (-b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - √α * S') t :=
  HasDerivAt.sub (HasDerivAt.mul (HasDerivAt.const_sub 2 h.deriv_b) h.deriv_τ)
    (HasDerivAt.const_mul (√α) h.deriv_S)

end RayOuterRates

variable {α P v : ℝ} {b C τ S N : ℝ → ℝ} {t Cr b' S' N' x e : ℝ}

/-- The remainder of `ρ'` after the term with `C_r`. -/
private theorem rho_remainder (hα : 0 < α) (hα₁ : α ≤ 1) (hP : 1 ≤ P)
    (h : RayOuterRates α P v b C τ S N t Cr b' S' N' x e) :
    let k := √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t)
    |-b' * τ t + (2 - b t) * x - √α * S'| ≤ 4 * (P ^ 2 / √α) * k := by
  intro k
  have hk₀ : 0 < k := (h.cosine_bounds hP).1
  have hP₀ : 0 < P := one_pos.trans_le hP
  set a := √α with haa
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have ha₂ : a ^ 2 = α := Real.sq_sqrt hα.le
  have ha₁ : a ≤ 1 := Real.sqrt_le_one.mpr hα₁
  have hPP : P ≤ P ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left hP₀.le hP
  have hPP' : P / a ≤ P ^ 2 / a := div_le_div_of_nonneg_right hPP ha.le
  have hP₂a : P ^ 2 ≤ P ^ 2 / a :=
    (le_div_iff₀ ha).2 (mul_le_of_le_one_right (sq_nonneg P) ha₁)
  have h₁ : |b' * τ t| ≤ P * (P * k) := by
    rw [abs_mul]
    exact mul_le_mul h.b'_le h.τ_le (abs_nonneg _) hP₀.le
  have h₂ : |(2 - b t) * x| ≤ 2 * (P * k / a) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [h.b_le])]
    exact mul_le_mul (by linarith only [h.b_nonneg]) h.x_le (abs_nonneg _) zero_le_two
  have h₃ : |a * S'| ≤ P * k / a := by
    rw [abs_mul, abs_of_pos ha]
    refine (mul_le_mul_of_nonneg_left h.S'_le ha.le).trans_eq ?_
    have g : a / α = 1 / a := by
      rw [← ha₂]
      field_simp
    have e : a * (P * k / α) = P * k * (a / α) := by ring
    change a * (P * k / α) = _
    rw [e, g, mul_one_div]
  have h₄ := mul_le_mul_of_nonneg_right hPP' hk₀.le
  have h₅ := mul_le_mul_of_nonneg_right hP₂a hk₀.le
  have e₁ : P / a * k = P * k / a := by ring
  have e₂ : P * (P * k) = P ^ 2 * k := by ring
  rw [e₁] at h₄
  rw [e₂] at h₁
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄, h₅]

/-- The magnitude `k` changes at most at the logarithmic rate `11 P³ / α`. -/
theorem outer_magnitude_deriv_le (hα : 0 < α) (hα₁ : α ≤ 1) (hP : 1 ≤ P) (hv : |v| ≤ P)
    (h : RayOuterRates α P v b C τ S N t Cr b' S' N' x e) :
    ∃ D, HasDerivAt (fun s ↦ √(((2 - b s) * τ s - √α * S s) ^ 2 + C s * N s)) D t ∧
      |D| ≤ 11 * P ^ 3 / α * √(((2 - b t) * τ t - √α * S t) ^ 2 + C t * N t) := by
  obtain ⟨hk₀, hC₀, hn, hCN⟩ := h.cosine_bounds hP
  have hrem := rho_remainder hα hα₁ hP h
  have dρ := h.hasDerivAt_rho
  have hx₃ := h.N'_le
  have dC := h.deriv_C
  set ρ := fun s ↦ (2 - b s) * τ s - √α * S s with hρ
  have hρt : (2 - b t) * τ t - √α * S t = ρ t := rfl
  rw [hρt] at hk₀ hn hCN hrem dρ hx₃ dC ⊢
  set k := √(ρ t ^ 2 + C t * N t) with hk
  set n := ρ t / k with hndef
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hP₂ : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
  have hP₁ : P ≤ P ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left hP₀.le hP
  set a := √α with haa
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have ha₂ : a ^ 2 = α := Real.sq_sqrt hα.le
  have ha₁ : a ≤ 1 := Real.sqrt_le_one.mpr hα₁
  have haα {y : ℝ} (hy : 0 ≤ y) : y / a ≤ y / α := by
    refine div_le_div_of_nonneg_left hy hα ?_
    rw [← ha₂, pow_two]
    exact mul_le_of_le_one_left ha.le ha₁
  have d₁ := HasDerivAt.sqrt (HasDerivAt.add (HasDerivAt.pow dρ 2)
    (HasDerivAt.mul dC h.deriv_N)) h.pos.ne'
  have hNk : N t ≤ P * k ^ 2 := by
    have h₁ : C t * N t ≤ k ^ 2 := by
      rw [hCN]
      exact mul_le_of_le_one_left (sq_nonneg k) (by linarith only [sq_nonneg n])
    have h₂ : 1 ≤ P * C t := by
      have := mul_le_mul_of_nonneg_left h.C_lower hP₀.le
      rwa [mul_one_div, div_self hP₀.ne'] at this
    have h₃ := mul_le_mul_of_nonneg_right h₂ h.nonneg
    have h₄ := mul_le_mul_of_nonneg_left h₁ hP₀.le
    linarith only [h₃, h₄]
  -- the three contributions
  have hCrN : |Cr * N t| ≤ P ^ 2 / α * k ^ 2 := by
    rw [abs_mul, abs_of_nonneg h.nonneg]
    refine (mul_le_mul h.Cr_le hNk h.nonneg (by positivity)).trans_eq ?_
    ring
  have hρ' : |-b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - a * S'| ≤
      5 * P ^ 2 / α * k := by
    have h₁ : |(2 - b t) * (-(Cr * N t) / (2 * k))| ≤ P ^ 2 / α * k := by
      rw [abs_mul, abs_of_nonneg (by linarith only [h.b_le]), abs_div, abs_neg,
        abs_of_pos (by positivity : 0 < 2 * k)]
      have h₂ : |Cr * N t| / (2 * k) ≤ P ^ 2 / α * k / 2 := by
        rw [div_le_iff₀ (by positivity)]
        refine hCrN.trans_eq ?_
        ring
      refine (mul_le_mul (by linarith only [h.b_nonneg] : 2 - b t ≤ 2) h₂ (by positivity)
        zero_le_two).trans_eq ?_
      ring
    have h₂ : 4 * (P ^ 2 / a) * k ≤ 4 * (P ^ 2 / α) * k := by
      have := haα (sq_nonneg P)
      gcongr
    have h₃ : -b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - a * S' =
        (2 - b t) * (-(Cr * N t) / (2 * k)) + (-b' * τ t + (2 - b t) * x - a * S') := by ring
    rw [h₃]
    refine (abs_add_le _ _).trans ((add_le_add h₁ (hrem.trans h₂)).trans_eq ?_)
    ring
  have hC' : |(Cr * ((2 - b t) * n - v * b t) + e) * N t| ≤ 5 * P ^ 3 / α * k ^ 2 := by
    have h₁ : |(2 - b t) * n - v * b t| ≤ 2 + 3 / 2 * P := by
      have g₁ : |(2 - b t) * n| ≤ 2 * 1 := by
        rw [abs_mul, abs_of_nonneg (by linarith only [h.b_le])]
        exact mul_le_mul (by linarith only [h.b_nonneg]) hn (abs_nonneg _) zero_le_two
      have g₂ : |v * b t| ≤ P * (3 / 2) := by
        rw [abs_mul, abs_of_nonneg h.b_nonneg]
        exact mul_le_mul hv h.b_le h.b_nonneg hP₀.le
      have g₃ := abs_sub ((2 - b t) * n) (v * b t)
      linarith only [g₁, g₂, g₃]
    have h₂ : |Cr * ((2 - b t) * n - v * b t) + e| ≤ 5 * P ^ 2 / α := by
      have g₁ : |Cr * ((2 - b t) * n - v * b t)| ≤ P / α * (2 + 3 / 2 * P) := by
        rw [abs_mul]
        exact mul_le_mul h.Cr_le h₁ (abs_nonneg _) (by positivity)
      have g₂ := h.e_le.trans (haα hP₀.le)
      refine (abs_add_le _ _).trans ((add_le_add g₁ g₂).trans ?_)
      rw [div_mul_eq_mul_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hα.le
      linarith only [hP₁, sq_nonneg P]
    rw [abs_mul, abs_of_nonneg h.nonneg]
    refine (mul_le_mul h₂ hNk h.nonneg (by positivity)).trans_eq ?_
    ring
  have hN' : |C t * N'| ≤ P ^ 2 / α * k ^ 2 := by
    rw [abs_mul, abs_of_pos hC₀]
    refine (mul_le_mul h.C_upper hx₃ (abs_nonneg _) hP₀.le).trans ?_
    have h₁ := mul_le_mul_of_nonneg_right (haα (sq_nonneg P)) (sq_nonneg k)
    refine le_of_eq_of_le ?_ h₁
    ring
  refine ⟨_, d₁, ?_⟩
  rw [abs_div, abs_of_pos (mul_pos two_pos hk₀ : (0 : ℝ) < 2 * √((ρ ^ 2 + C * N) t))]
  change _ / (2 * k) ≤ _
  rw [div_le_iff₀ (by positivity)]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  have hρk : |ρ t| ≤ k := by
    have h₁ : ρ t = n * k := (div_mul_cancel₀ _ hk₀.ne').symm
    rw [h₁, abs_mul, abs_of_pos hk₀]
    exact mul_le_of_le_one_left hk₀.le hn
  have h₁ : |2 * ρ t * (-b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - a * S')| ≤
      2 * k * (5 * P ^ 2 / α * k) := by
    rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    exact mul_le_mul (by linarith only [hρk]) hρ' (abs_nonneg _) (by positivity)
  have h₂ : P ^ 2 / α * k ^ 2 ≤ P ^ 3 / α * k ^ 2 := by gcongr
  have e₁ : 2 * k * (5 * P ^ 2 / α * k) = 10 * (P ^ 2 / α * k ^ 2) := by ring
  have e₂ : 5 * P ^ 3 / α * k ^ 2 = 5 * (P ^ 3 / α * k ^ 2) := by ring
  have e₃ : 11 * P ^ 3 / α * k * (2 * k) = 22 * (P ^ 3 / α * k ^ 2) := by ring
  rw [e₁] at h₁
  rw [e₂] at hC'
  rw [e₃]
  have h₃ := abs_add_le (2 * ρ t * (-b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - a * S'))
    ((Cr * ((2 - b t) * n - v * b t) + e) * N t + C t * N')
  have h₄ := abs_add_le ((Cr * ((2 - b t) * n - v * b t) + e) * N t) (C t * N')
  have h₅ : 0 ≤ P ^ 3 / α * k ^ 2 := by positivity
  linarith only [h₁, h₂, h₃, h₄, h₅, hC', hN']

/-- For controls `v = -1 + O(α)` the derivative of the cosine is bounded below by
`-P² (1 + n)² / α` up to `O(1 / √α)`. -/
theorem outer_cosine_deriv_ge (hα : 0 < α) (hα₁ : α ≤ 1) (hP : 1 ≤ P) (hv : |v + 1| ≤ P * α)
    (h : RayOuterRates α P v b C τ S N t Cr b' S' N' x e) :
    let n := fun s ↦ ((2 - b s) * τ s - √α * S s) /
      √(((2 - b s) * τ s - √α * S s) ^ 2 + C s * N s)
    ∃ D, HasDerivAt n D t ∧ -(P ^ 2 / α * (1 + n t) ^ 2) - 8 * P ^ 3 / √α ≤ D := by
  intro nn
  obtain ⟨hk₀, hC₀, hn, hCN⟩ := h.cosine_bounds hP
  have hrem := rho_remainder hα hα₁ hP h
  have dρ := h.hasDerivAt_rho
  have hx₃ := h.N'_le
  have dC := h.deriv_C
  have hpos := h.pos
  set ρ := fun s ↦ (2 - b s) * τ s - √α * S s with hρ
  have hρt : (2 - b t) * τ t - √α * S t = ρ t := rfl
  rw [hρt] at hk₀ hn hCN hrem dρ hx₃ dC hpos
  set k := √(ρ t ^ 2 + C t * N t) with hk
  set n := ρ t / k with hndef
  refine ⟨_, hasDerivAt_outer_cosine hpos hC₀.ne' dρ dC h.deriv_N, ?_⟩
  change -(P ^ 2 / α * (1 + n) ^ 2) - _ ≤ (1 - n ^ 2) * (_ / k) -
    n * ((1 - n ^ 2) / 2 * (_ / C t) + C t * N' / (2 * k ^ 2))
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hP₂ : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by norm_num)
  set a := √α with haa
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have ha₂ : a ^ 2 = α := Real.sq_sqrt hα.le
  have ha₁ : a ≤ 1 := Real.sqrt_le_one.mpr hα₁
  let x₁ := (-b' * τ t + (2 - b t) * x - a * S') / k
  let x₂ := e / C t
  let x₃ := C t * N' / (2 * k ^ 2)
  let Q := -Cr / C t
  have hn₁ := (abs_le.mp hn).1
  have hn₂ := (abs_le.mp hn).2
  have hnsq : n ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg n) hn
  have hn₀ := sq_nonneg n
  have hmain : (1 - n ^ 2) * ((-b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - a * S') / k) -
      n * ((1 - n ^ 2) / 2 * ((Cr * ((2 - b t) * n - v * b t) + e) / C t) + x₃) =
        (1 - n ^ 2) / 2 * Q * ((2 - b t) - n * v * b t) +
          ((1 - n ^ 2) * x₁ - n * ((1 - n ^ 2) / 2 * x₂) - n * x₃) := by
    have hN : N t = (1 - n ^ 2) * k ^ 2 / C t := by
      rw [← hCN]
      field_simp
    have h₁ : (-b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - a * S') / k =
        (2 - b t) * ((1 - n ^ 2) / 2 * Q) + x₁ := by
      rw [hN]
      change _ = (2 - b t) * ((1 - n ^ 2) / 2 * (-Cr / C t)) +
        (-b' * τ t + (2 - b t) * x - a * S') / k
      field_simp
      ring
    have h₂ : (Cr * ((2 - b t) * n - v * b t) + e) / C t =
        -Q * ((2 - b t) * n - v * b t) + x₂ := by
      change _ = -(-Cr / C t) * _ + e / C t
      ring
    rw [h₁, h₂]
    ring
  rw [hmain]
  have hbx₁ : |x₁| ≤ 4 * (P ^ 2 / a) := by
    change |(_ : ℝ) / k| ≤ _
    rw [abs_div, abs_of_pos hk₀, div_le_iff₀ hk₀]
    exact hrem
  have hC₁ : 1 ≤ C t * P := (div_le_iff₀ hP₀).1 h.C_lower
  have hbx₂ : |x₂| ≤ P ^ 2 / a := by
    change |e / C t| ≤ _
    rw [abs_div, abs_of_pos hC₀, div_le_iff₀ hC₀]
    have h₂ := mul_le_mul_of_nonneg_left hC₁ (div_nonneg hP₀.le ha.le)
    refine h.e_le.trans (le_of_eq_of_le (mul_one _).symm (h₂.trans_eq ?_))
    ring
  have hbx₃ : |x₃| ≤ P ^ 2 / a := by
    change |C t * N' / (2 * k ^ 2)| ≤ _
    have h₂ : 0 < 2 * k ^ 2 := by positivity
    rw [abs_div, abs_of_pos h₂, div_le_iff₀ h₂, abs_mul, abs_of_pos hC₀]
    refine (mul_le_mul h.C_upper hx₃ (abs_nonneg _) hP₀.le).trans ?_
    have h₃ : 0 ≤ P ^ 2 / a * k ^ 2 := by positivity
    have e₁ : P * (P * k ^ 2 / a) = P ^ 2 / a * k ^ 2 := by ring
    linarith only [h₃, e₁]
  have hPa : 0 ≤ P ^ 2 / a := by positivity
  have hrem' : |(1 - n ^ 2) * x₁ - n * ((1 - n ^ 2) / 2 * x₂) - n * x₃| ≤ 6 * (P ^ 2 / a) := by
    have h₁ : |(1 - n ^ 2) * x₁| ≤ 4 * (P ^ 2 / a) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hnsq])]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hn₀])).trans hbx₁
    have h₂ : |n * ((1 - n ^ 2) / 2 * x₂)| ≤ P ^ 2 / a := by
      rw [abs_mul, abs_mul, abs_of_nonneg (a := (1 - n ^ 2) / 2) (by linarith only [hnsq])]
      have h₃ : (1 - n ^ 2) / 2 * |x₂| ≤ P ^ 2 / a :=
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hn₀])).trans hbx₂
      have h₄ : 0 ≤ (1 - n ^ 2) / 2 * |x₂| :=
        mul_nonneg (by linarith only [hnsq]) (abs_nonneg _)
      exact (mul_le_of_le_one_left h₄ hn).trans h₃
    have h₃ : |n * x₃| ≤ P ^ 2 / a := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans hbx₃
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  -- the leading term
  have hQ : |Q| ≤ P ^ 2 / α := by
    change |-Cr / C t| ≤ _
    rw [abs_div, abs_neg, abs_of_pos hC₀, div_le_iff₀ hC₀]
    have h₂ := mul_le_mul_of_nonneg_left hC₁ (div_nonneg hP₀.le hα.le)
    refine h.Cr_le.trans (le_of_eq_of_le (mul_one _).symm (h₂.trans_eq ?_))
    ring
  have hbr : |(2 - b t) - n * v * b t| ≤ (1 + n) + 4 * (P * α) := by
    have e₁ : (2 - b t) - n * v * b t =
        (1 + n) + (-(b t - 1) - n * ((v + 1) * b t) + n * (b t - 1)) := by ring
    have h₁ : |n * ((v + 1) * b t)| ≤ 3 / 2 * (P * α) := by
      rw [abs_mul, abs_mul, abs_of_nonneg h.b_nonneg]
      have g₁ : |v + 1| * b t ≤ P * α * (3 / 2) :=
        mul_le_mul hv h.b_le h.b_nonneg (by positivity)
      have g₂ : 0 ≤ |v + 1| * b t := mul_nonneg (abs_nonneg _) h.b_nonneg
      linarith only [g₁, mul_le_of_le_one_left g₂ hn]
    have h₂ : |n * (b t - 1)| ≤ P * α := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans h.b_sub
    have h₃ := h.b_sub
    rw [e₁]
    have hPα : 0 ≤ P * α := by positivity
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hn₁, hPα]
  have hlead : |(1 - n ^ 2) / 2 * Q * ((2 - b t) - n * v * b t)| ≤
      P ^ 2 / α * (1 + n) ^ 2 + 2 * P ^ 3 := by
    have h₀ : 0 ≤ (1 - n ^ 2) / 2 := by linarith only [hnsq]
    have h₁ : |(1 - n ^ 2) / 2 * Q| ≤ (1 - n ^ 2) / 2 * (P ^ 2 / α) := by
      rw [abs_mul, abs_of_nonneg h₀]
      exact mul_le_mul_of_nonneg_left hQ h₀
    rw [abs_mul]
    refine (mul_le_mul h₁ hbr (abs_nonneg _) (by positivity)).trans ?_
    have h₂ : (1 - n ^ 2) / 2 * (1 + n) ≤ (1 + n) ^ 2 := by
      have g : (1 + n) ^ 2 - (1 - n ^ 2) / 2 * (1 + n) = (1 + n) ^ 2 * ((1 + n) / 2) := by ring
      have g' : 0 ≤ (1 + n) ^ 2 * ((1 + n) / 2) :=
        mul_nonneg (sq_nonneg _) (by linarith only [hn₁])
      linarith only [g, g']
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ P ^ 2 / α)
    have e₁ : (1 - n ^ 2) / 2 * (P ^ 2 / α) * (1 + n + 4 * (P * α)) =
        P ^ 2 / α * ((1 - n ^ 2) / 2 * (1 + n)) + 2 * (1 - n ^ 2) * P ^ 3 := by
      field_simp
      ring
    rw [e₁]
    have h₄ : 2 * (1 - n ^ 2) * P ^ 3 ≤ 2 * P ^ 3 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith only [hn₀]
    linarith only [h₃, h₄]
  have h₁ : 2 * P ^ 3 ≤ 2 * (P ^ 3 / a) := by
    have : P ^ 3 ≤ P ^ 3 / a := (le_div_iff₀ ha).2 (mul_le_of_le_one_right (by positivity) ha₁)
    linarith only [this]
  have h₂ : P ^ 2 / a ≤ P ^ 3 / a := div_le_div_of_nonneg_right hP₂ ha.le
  have e₁ : 8 * P ^ 3 / a = 8 * (P ^ 3 / a) := by ring
  rw [e₁]
  linarith only [(abs_le.mp hlead).1, (abs_le.mp hrem').1, h₁, h₂]

end NLW
