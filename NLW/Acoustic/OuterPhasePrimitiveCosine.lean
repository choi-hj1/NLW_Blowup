module

public import NLW.Angular.IncidentJets
public import NLW.Angular.CosInverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cosine waves near the initial time

Theorem 2: the waves of the two sides agree at `κ = 1`. The incident and the outgoing waves are both
of the form `α(κ) a cos w` with `w + β(κ) a cos w = z`, where `a` is the value of the amplitude at
the foot of the ray. If `α(1) = 1`, `β(1) = 0` and the ray starts at the point, the wave and its
derivative in the phase differ from `A(y) cos z` and its derivative by `O(|κ - 1|)`. -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The derivative of the cosine profile in the angle, for `|t| < 1`. -/
theorem hasDerivAt_outerPhaseCosine {t : ℝ} (ht : |t| < 1) (z : ℝ) :
    HasDerivAt (fun z ↦ burgCosProfile (t, z))
      (-(Real.sin (burgInverse (t, z)) / (1 - t * Real.sin (burgInverse (t, z))))) z := by
  have hline : HasDerivAt (fun z : ℝ ↦ ((t, z) : ℝ × ℝ)) (0, 1) z :=
    (hasDerivAt_const z t).prodMk (hasDerivAt_id' z)
  have h₁ := (has_fderiv_at_burg_inverse (p := (t, z)) ht).comp_hasDerivAt z hline
  rw [burg_inverse_fderiv_apply] at h₁
  have h₂ := (Real.hasDerivAt_cos (burgInverse (t, z))).comp z h₁
  refine h₂.congr_deriv ?_
  ring

/-- The cosine profile and its derivative differ from the cosine and its derivative by at most
`3 |t|`. -/
theorem abs_outerPhaseCosine_sub_le {t : ℝ} (ht : |t| ≤ 1 / 2) (z : ℝ) :
    |burgCosProfile (t, z) - Real.cos z| ≤ 3 * |t| ∧
      |-(Real.sin (burgInverse (t, z)) / (1 - t * Real.sin (burgInverse (t, z)))) + Real.sin z| ≤
        3 * |t| := by
  set w := burgInverse (t, z) with hw
  have hspec : w + t * Real.cos w = z := burg_inverse_spec t z
  have hwz : |w - z| ≤ |t| := by
    have h₁ : w - z = -(t * Real.cos w) := by linarith only [hspec]
    rw [h₁, abs_neg, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_cos_le_one w)
  have hcos : |Real.cos w - Real.cos z| ≤ |w - z| := Real.abs_cos_sub_cos_le w z
  have hsin : |Real.sin w - Real.sin z| ≤ |w - z| := Real.abs_sin_sub_sin_le w z
  have ht₀ := abs_nonneg t
  constructor
  · change |Real.cos w - Real.cos z| ≤ _
    linarith only [hcos, hwz, ht₀]
  · have hs := Real.abs_sin_le_one w
    have hts : |t * Real.sin w| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right ht₀ hs
    have hden : 1 / 2 ≤ 1 - t * Real.sin w := by linarith only [(abs_le.mp hts).2, ht]
    have hden₀ : 0 < 1 - t * Real.sin w := by linarith only [hden]
    have h₁ : -(Real.sin w / (1 - t * Real.sin w)) + Real.sin z =
        -(Real.sin w - Real.sin z) - Real.sin w * (t * Real.sin w / (1 - t * Real.sin w)) := by
      have h₀ : 1 / (1 - t * Real.sin w) = 1 + t * Real.sin w / (1 - t * Real.sin w) := by
        rw [div_eq_iff hden₀.ne', add_mul, div_mul_cancel₀ _ hden₀.ne']
        ring
      rw [div_eq_mul_one_div (Real.sin w), h₀]
      ring
    have h₂ : |t * Real.sin w / (1 - t * Real.sin w)| ≤ 2 * |t| := by
      rw [abs_div, abs_of_pos hden₀, div_le_iff₀ hden₀]
      have h₃ := mul_le_mul_of_nonneg_left hden (show 0 ≤ 2 * |t| by positivity)
      linarith only [h₃, hts]
    rw [h₁]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    have h₄ : |Real.sin w| * |t * Real.sin w / (1 - t * Real.sin w)| ≤ 1 * (2 * |t|) :=
      mul_le_mul hs h₂ (abs_nonneg _) zero_le_one
    linarith only [hsin, hwz, h₄]

/-- A continuously differentiable function on the line differs from its value at one by `O(1 - κ)`
on `[0, 1]`. -/
private theorem exists_lipschitz_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V}
    (hf : ContDiff ℝ 1 f) : ∃ C ≥ (0 : ℝ), ∀ κ ∈ Icc (0 : ℝ) 1, ‖f κ - f 1‖ ≤ C * (1 - κ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  refine ⟨|C|, abs_nonneg C, fun κ hκ ↦ ?_⟩
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x hx ↦ (hC x hx).trans (le_abs_self C))
      (right_mem_Icc.mpr zero_le_one) hκ
  refine h.trans_eq ?_
  rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hκ.2)]

/-- A family of cosine waves near `κ = 1`. For continuously differentiable `α`, `β` and a
translation `T` with `α(1) = 1`, `β(1) = 0`, `T(1) = 0`, and amplitudes `A` of size at most `a₀`
with Lipschitz constant `L₀`: the wave `α(κ) a cos w`, `a = A(y - T(κ))`, `w + β(κ) a cos w = z`,
and its derivative in `z` differ from `A(y) cos z` and `-A(y) sin z` by at most `C (1 - κ)` for
`0 ≤ κ ≤ 1`, if `|β(κ) a| ≤ 1 / 2`. The constant depends on `α`, `β`, `T`, `a₀`, `L₀` only. -/
theorem exists_outerPhaseCosine_near_one {α β : ℝ → ℝ} {T : ℝ → ℝ × ℝ} (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (hT : ContDiff ℝ 1 T) (hα₁ : α 1 = 1) (hβ₁ : β 1 = 0) (hT₁ : T 1 = 0)
    {a₀ L₀ : ℝ} (ha₀ : 0 ≤ a₀) (hL₀ : 0 ≤ L₀) : ∃ C ≥ (0 : ℝ), ∀ A : ℝ × ℝ → ℝ, (∀ y, |A y| ≤ a₀) →
      (∀ y y', |A y - A y'| ≤ L₀ * ‖y - y'‖) → ∀ κ ∈ Icc (0 : ℝ) 1, ∀ y : ℝ × ℝ,
        |β κ * A (y - T κ)| ≤ 1 / 2 → ∀ z : ℝ, ∃ q' : ℝ,
          HasDerivAt (fun z ↦ α κ * A (y - T κ) * burgCosProfile (β κ * A (y - T κ), z)) q' z ∧
            |α κ * A (y - T κ) * burgCosProfile (β κ * A (y - T κ), z) - A y * Real.cos z| ≤
              C * (1 - κ) ∧ |q' + A y * Real.sin z| ≤ C * (1 - κ) := by
  obtain ⟨c₁, hc₁, h₁⟩ := exists_lipschitz_one hα
  obtain ⟨c₂, hc₂, h₂⟩ := exists_lipschitz_one hT
  obtain ⟨c₃, hc₃, h₃⟩ := exists_lipschitz_one hβ
  refine ⟨3 * (1 + c₁) * a₀ * (c₃ * a₀) + (c₁ * a₀ + L₀ * c₂), by positivity, ?_⟩
  intro A hA hAL κ hκ y ht z
  set h := 1 - κ with hh
  have hh₀ : 0 ≤ h := sub_nonneg.mpr hκ.2
  have hh₁ : h ≤ 1 := by linarith only [hh, hκ.1]
  set a := A (y - T κ) with ha
  set t := β κ * a with htdef
  have b₁ : |α κ - 1| ≤ c₁ * h := by
    have := h₁ κ hκ
    rwa [hα₁, Real.norm_eq_abs] at this
  have b₂ : |a - A y| ≤ L₀ * (c₂ * h) := by
    refine (hAL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL₀)
    have := h₂ κ hκ
    rw [hT₁, sub_zero] at this
    rwa [sub_sub_cancel_left, norm_neg]
  have b₃ : |t| ≤ c₃ * h * a₀ := by
    have := h₃ κ hκ
    rw [hβ₁, sub_zero, Real.norm_eq_abs] at this
    rw [htdef, abs_mul]
    exact mul_le_mul this (hA _) (abs_nonneg _) (by positivity)
  have hα₂ : |α κ| ≤ 1 + c₁ := by
    have h₄ : α κ = 1 + (α κ - 1) := by ring
    rw [h₄]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    have := mul_le_mul_of_nonneg_left hh₁ hc₁
    linarith only [b₁, this]
  have hαa : |α κ * a| ≤ (1 + c₁) * a₀ := by
    rw [abs_mul]
    exact mul_le_mul hα₂ (hA _) (abs_nonneg _) (by positivity)
  have hdiff : |α κ * a - A y| ≤ (c₁ * a₀ + L₀ * c₂) * h := by
    have h₄ : α κ * a - A y = (α κ - 1) * a + (a - A y) := by ring
    rw [h₄]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h₅ : |α κ - 1| * |a| ≤ c₁ * h * a₀ := mul_le_mul b₁ (hA _) (abs_nonneg _) (by positivity)
    linarith only [h₅, b₂]
  obtain ⟨p₁, p₂⟩ := abs_outerPhaseCosine_sub_le ht z
  have hd := (hasDerivAt_outerPhaseCosine (ht.trans_lt (by norm_num)) z).const_mul (α κ * a)
  have hbig {x : ℝ} (hx : |x| ≤ 3 * |t|) : |α κ * a * x| ≤ 3 * (1 + c₁) * a₀ * (c₃ * a₀) * h := by
    rw [abs_mul]
    calc _ ≤ (1 + c₁) * a₀ * (3 * (c₃ * h * a₀)) :=
          mul_le_mul hαa (hx.trans (mul_le_mul_of_nonneg_left b₃ (by norm_num))) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  refine ⟨_, hd, ?_, ?_⟩
  · have h₄ : α κ * a * burgCosProfile (t, z) - A y * Real.cos z =
        α κ * a * (burgCosProfile (t, z) - Real.cos z) + (α κ * a - A y) * Real.cos z := by ring
    rw [h₄]
    refine (abs_add_le _ _).trans ?_
    have h₅ : |(α κ * a - A y) * Real.cos z| ≤ (c₁ * a₀ + L₀ * c₂) * h := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one z)).trans hdiff
    linarith only [hbig p₁, h₅]
  · set s := -(Real.sin (burgInverse (t, z)) / (1 - t * Real.sin (burgInverse (t, z))))
    have h₄ : α κ * a * s + A y * Real.sin z = α κ * a * (s + Real.sin z) - (α κ * a - A y) * Real.sin z := by
      ring
    rw [h₄]
    refine (abs_sub _ _).trans ?_
    have h₅ : |(α κ * a - A y) * Real.sin z| ≤ (c₁ * a₀ + L₀ * c₂) * h := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one z)).trans hdiff
    linarith only [hbig p₂, h₅]

end NLW
