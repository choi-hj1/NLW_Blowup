module

public import NLW.Statement
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slope of the outer cosine from the round ray equations

Step 1 of the proof of Lemma 7.6, the region `2 ≤ κ ≤ K`. Along a ray write `S = U · η` and `N =
|η|²`, so that `ρ = (2 - b) τ - √α S`, `k² = ρ² + C N` and `n = ρ / k`. In the derivative of `n` the
terms of size `1 / α` combine exactly to `(1 - n²) / 2 · (-C_r / C) · ((2 - b) - n v b)`. Hence the
slope needs a lower bound for `-α C_r / C` only, and the control enters through the product `n v`.

* `hasDerivAt_outer_cosine`: the exact derivative.
* `outer_cosine_slope_ge`: the lower bound `c₀ / (16 α)`, with polynomial losses `P`.
* `eventually_outer_cosine_budget`: the smallness condition for `P = ε ^ (-m)`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace NLW

/-- The derivative of `n = ρ / k`, `k² = ρ² + C N`, in terms of the derivatives of
`ρ`, `C` and `N`. -/
theorem hasDerivAt_outer_cosine {ρ C N : ℝ → ℝ} {t ρ' C' N' : ℝ}
    (hk : 0 < ρ t ^ 2 + C t * N t) (hC : C t ≠ 0)
    (dρ : HasDerivAt ρ ρ' t) (dC : HasDerivAt C C' t) (dN : HasDerivAt N N' t) :
    let k := Real.sqrt (ρ t ^ 2 + C t * N t)
    let n := ρ t / k
    HasDerivAt (fun s ↦ ρ s / Real.sqrt (ρ s ^ 2 + C s * N s))
      ((1 - n ^ 2) * (ρ' / k) - n * ((1 - n ^ 2) / 2 * (C' / C t) + C t * N' / (2 * k ^ 2))) t := by
  intro k n
  have hk₀ : 0 < k := Real.sqrt_pos.mpr hk
  have hk₂ : k ^ 2 = ρ t ^ 2 + C t * N t := Real.sq_sqrt hk.le
  have d₁ := HasDerivAt.sqrt (HasDerivAt.add (HasDerivAt.pow dρ 2) (HasDerivAt.mul dC dN)) hk.ne'
  refine (HasDerivAt.div dρ d₁ hk₀.ne').congr_deriv ?_
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
  change (ρ' * k - ρ t * (_ / (2 * k))) / k ^ 2 = _
  have hn : n = ρ t / k := rfl
  have hN : N t = (k ^ 2 - ρ t ^ 2) / C t := by
    rw [hk₂]
    field_simp
    ring
  rw [hn, hN]
  have := hk₀.ne'
  field_simp
  ring

/-- **The outer slope** (step 1 of the proof of Lemma 7.6). The hypotheses are (7.12) and (7.13)
with remainders of the sizes given by (7.18) with polynomial losses `P`, and the lower bound of `-α
C_r / C` from (2.8). The control bound `V` restricts only `n₀`. -/
theorem outer_cosine_slope_ge {b C τ S N : ℝ → ℝ} {t α P V v c₀ Cr b' S' N' x e : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hP : 1 ≤ P) (hc₀ : 0 < c₀) (hv : |v| ≤ V)
    (hsmall : 6 * P ^ 2 * Real.sqrt α ≤ c₀ / 32)
    (hb₀ : 0 ≤ b t) (hb₁ : b t ≤ 3 / 2) (hC : 1 / P ≤ C t) (hCP : C t ≤ P)
    (hCr : c₀ ≤ -(α * Cr) / C t) :
    let ρ := fun s ↦ (2 - b s) * τ s - Real.sqrt α * S s
    let k := Real.sqrt (ρ t ^ 2 + C t * N t)
    let n := ρ t / k
    0 < ρ t ^ 2 + C t * N t → |n| ≤ 1 / 4 → 6 * V * |n| ≤ 1 →
    HasDerivAt b b' t → HasDerivAt C (Cr * ((2 - b t) * n - v * b t) + e) t →
    HasDerivAt τ (-(Cr * N t) / (2 * k) + x) t → HasDerivAt S S' t → HasDerivAt N N' t →
    |b'| ≤ P → |e| ≤ P / Real.sqrt α → |x| ≤ P * k / Real.sqrt α → |τ t| ≤ P * k →
    |S'| ≤ P * k / α → |N'| ≤ P * k ^ 2 / Real.sqrt α →
    ∃ D, HasDerivAt (fun s ↦ ρ s / Real.sqrt (ρ s ^ 2 + C s * N s)) D t ∧ c₀ / (16 * α) ≤ D := by
  intro ρ k n hk hn hnV db dC dτ dS dN hb' he hx hτ hS' hN'
  let a := Real.sqrt α
  have ha : 0 < a := Real.sqrt_pos.mpr hα
  have ha₂ : a ^ 2 = α := Real.sq_sqrt hα.le
  have ha₁ : a ≤ 1 := Real.sqrt_le_one.mpr hα₁
  have hP₀ : 0 < P := one_pos.trans_le hP
  have hC₀ : 0 < C t := (one_div_pos.mpr hP₀).trans_le hC
  have hk₀ : 0 < k := Real.sqrt_pos.mpr hk
  have hk₂ : k ^ 2 = ρ t ^ 2 + C t * N t := Real.sq_sqrt hk.le
  have dρ : HasDerivAt ρ (-b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - a * S') t :=
    HasDerivAt.sub (HasDerivAt.mul (HasDerivAt.const_sub 2 db) dτ) (HasDerivAt.const_mul a dS)
  refine ⟨_, hasDerivAt_outer_cosine hk hC₀.ne' dρ dC dN, ?_⟩
  change _ ≤ (1 - n ^ 2) * (_ / k) - n * ((1 - n ^ 2) / 2 * (_ / C t) + C t * N' / (2 * k ^ 2))
  -- the remainders
  let x₁ := (-b' * τ t + (2 - b t) * x - a * S') / k
  let x₂ := e / C t
  let x₃ := C t * N' / (2 * k ^ 2)
  let Q := -Cr / C t
  have hNk : C t * N t = (1 - n ^ 2) * k ^ 2 := by
    have hnk : n * k = ρ t := div_mul_cancel₀ _ hk₀.ne'
    linear_combination (-1 : ℝ) * hk₂ + (n * k + ρ t) * hnk
  have hmain : (1 - n ^ 2) * ((-b' * τ t + (2 - b t) * (-(Cr * N t) / (2 * k) + x) - a * S') / k) -
      n * ((1 - n ^ 2) / 2 * ((Cr * ((2 - b t) * n - v * b t) + e) / C t) + x₃) =
        (1 - n ^ 2) / 2 * Q * ((2 - b t) - n * v * b t) +
          ((1 - n ^ 2) * x₁ - n * ((1 - n ^ 2) / 2 * x₂) - n * x₃) := by
    have hN : N t = (1 - n ^ 2) * k ^ 2 / C t := by
      rw [← hNk]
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
  have hn₂ : n ^ 2 ≤ 1 / 16 := by
    have h := pow_le_pow_left₀ (abs_nonneg n) hn 2
    rw [sq_abs] at h
    linarith only [h]
  have hn₀ := sq_nonneg n
  -- the size of the remainders
  have hPa : P ≤ P / a := (le_div_iff₀ ha).2 (mul_le_of_le_one_right hP₀.le ha₁)
  have hPP : P ≤ P ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_left hP₀.le hP
  have hPP' : P / a ≤ P ^ 2 / a := div_le_div_of_nonneg_right hPP ha.le
  have hP₂a : P ^ 2 ≤ P ^ 2 / a :=
    (le_div_iff₀ ha).2 (mul_le_of_le_one_right (sq_nonneg P) ha₁)
  have hx₁ : |x₁| ≤ 4 * (P ^ 2 / a) := by
    change |(_ : ℝ) / k| ≤ _
    rw [abs_div, abs_of_pos hk₀, div_le_iff₀ hk₀]
    have h₁ : |b' * τ t| ≤ P * (P * k) := by
      rw [abs_mul]
      exact mul_le_mul hb' hτ (abs_nonneg _) hP₀.le
    have h₂ : |(2 - b t) * x| ≤ 2 * (P * k / a) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hb₁])]
      exact mul_le_mul (by linarith only [hb₀]) hx (abs_nonneg _) zero_le_two
    have h₃ : |a * S'| ≤ P * k / a := by
      rw [abs_mul, abs_of_pos ha]
      refine (mul_le_mul_of_nonneg_left hS' ha.le).trans_eq ?_
      rw [← ha₂]
      field_simp
    have h₄ := mul_le_mul_of_nonneg_right hPP' hk₀.le
    have h₅ := mul_le_mul_of_nonneg_right hP₂a hk₀.le
    have e₁ : P / a * k = P * k / a := by ring
    have e₂ : P * (P * k) = P ^ 2 * k := by ring
    rw [e₁] at h₄
    rw [e₂] at h₁
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄, h₅]
  have hx₂ : |x₂| ≤ P ^ 2 / a := by
    change |e / C t| ≤ _
    rw [abs_div, abs_of_pos hC₀, div_le_iff₀ hC₀]
    have h₁ : 1 ≤ C t * P := (div_le_iff₀ hP₀).1 hC
    have h₂ := mul_le_mul_of_nonneg_left h₁ (div_nonneg hP₀.le ha.le)
    refine he.trans (le_of_eq_of_le (mul_one _).symm (h₂.trans_eq ?_))
    ring
  have hx₃ : |x₃| ≤ P ^ 2 / a := by
    change |C t * N' / (2 * k ^ 2)| ≤ _
    have h₂ : 0 < 2 * k ^ 2 := by positivity
    rw [abs_div, abs_of_pos h₂, div_le_iff₀ h₂, abs_mul, abs_of_pos hC₀]
    refine (mul_le_mul hCP hN' (abs_nonneg _) hP₀.le).trans ?_
    have h₃ : 0 ≤ P ^ 2 / a * k ^ 2 := by positivity
    have e₁ : P * (P * k ^ 2 / a) = P ^ 2 / a * k ^ 2 := by ring
    linarith only [h₃, e₁]
  have hrem : |(1 - n ^ 2) * x₁ - n * ((1 - n ^ 2) / 2 * x₂) - n * x₃| ≤ 6 * (P ^ 2 / a) := by
    have h₀ : 0 ≤ P ^ 2 / a := by positivity
    have h₁ : |(1 - n ^ 2) * x₁| ≤ 4 * (P ^ 2 / a) := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hn₂])]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hn₀])).trans hx₁
    have h₂ : |n * ((1 - n ^ 2) / 2 * x₂)| ≤ P ^ 2 / a := by
      rw [abs_mul, abs_mul, abs_of_nonneg (a := (1 - n ^ 2) / 2) (by linarith only [hn₂])]
      have h₃ : (1 - n ^ 2) / 2 * |x₂| ≤ P ^ 2 / a :=
        (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hn₀])).trans hx₂
      have h₄ : 0 ≤ (1 - n ^ 2) / 2 * |x₂| :=
        mul_nonneg (by linarith only [hn₂]) (abs_nonneg _)
      exact (mul_le_of_le_one_left h₄ (by linarith only [hn])).trans h₃
    have h₃ : |n * x₃| ≤ P ^ 2 / a := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hn])).trans hx₃
    rw [abs_le] at h₁ h₂ h₃ ⊢
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  have hsm : 6 * (P ^ 2 / a) ≤ c₀ / 32 / α := by
    rw [le_div_iff₀ hα, ← ha₂]
    refine le_of_eq_of_le ?_ hsmall
    change _ = 6 * P ^ 2 * a
    field_simp
  -- the leading term
  have hQ : c₀ / α ≤ Q := by
    rw [div_le_iff₀ hα]
    refine hCr.trans_eq ?_
    change _ = -Cr / C t * α
    ring
  have hQ₀ : 0 < c₀ / α := div_pos hc₀ hα
  have hbr : 1 / 4 ≤ (2 - b t) - n * v * b t := by
    have h₁ : |n * v * b t| ≤ |n| * V * (3 / 2) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hb₀]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) hb₁ hb₀
        (mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans hv))
    linarith only [(abs_le.mp h₁).2, hnV, hb₁]
  have hlead : 15 / 128 * (c₀ / α) ≤ (1 - n ^ 2) / 2 * Q * ((2 - b t) - n * v * b t) := by
    have h₁ : 15 / 32 * (c₀ / α) ≤ (1 - n ^ 2) / 2 * Q :=
      mul_le_mul (by linarith only [hn₂]) hQ hQ₀.le (by linarith only [hn₂])
    have h₂ := mul_le_mul h₁ hbr (by norm_num) ((by positivity : 0 ≤ 15 / 32 * (c₀ / α)).trans h₁)
    linarith only [h₂]
  have e₁ : c₀ / (16 * α) = 1 / 16 * (c₀ / α) := by ring
  have e₂ : c₀ / 32 / α = 1 / 32 * (c₀ / α) := by ring
  rw [e₁]
  rw [e₂] at hsm
  linarith only [hlead, hsm, (abs_le.mp hrem).1, hQ₀]

/-- The smallness condition of `outer_cosine_slope_ge` for losses `ε ^ (-m)`; the
power bound on `α` holds for the rounded exponent (`RoundedExponentPowerBounds`). -/
theorem eventually_outer_cosine_budget (m : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, α ≤ ε ^ (4 * m + 2) →
      6 * ((ε ^ m)⁻¹) ^ 2 * Real.sqrt α ≤ c₀ / 32 := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, (hid.const_mul 6).eventually
    (Iio_mem_nhds (by rw [mul_zero]; positivity : 6 * (0 : ℝ) < c₀ / 32))] with ε hε h
  simp only [mem_Ioi] at hε h
  intro α hα
  have h₁ : Real.sqrt α ≤ ε ^ (2 * m + 1) := by
    refine (Real.sqrt_le_sqrt hα).trans_eq ?_
    rw [show ε ^ (4 * m + 2) = (ε ^ (2 * m + 1)) ^ 2 by ring]
    exact Real.sqrt_sq (pow_nonneg hε.le _)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (le_of_eq_of_le ?_ h.le)
  have := hε.ne'
  field_simp
  ring

end NLW
