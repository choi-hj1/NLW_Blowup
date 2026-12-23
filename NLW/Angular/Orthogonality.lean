module

public import NLW.Angular.Harmonic
public import NLW.Angular.PhaseChoice

import NLW.Angular.ProductToSum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Quadratic and cubic means of the prescribed angular modes -/

public section

namespace NLW

/-- The cosine mode for an indexed angular label and its prescribed offset. -/
@[expose] noncomputable def angularCos (N : ℕ) (i : AngularIndex N) (θ : ℝ × ℝ) : ℝ :=
  Real.cos (angularPhase (angularLabel N i) (angularOffset N i) θ)

/-- The sine mode for an indexed angular label and its prescribed offset. -/
@[expose] noncomputable def angularSin (N : ℕ) (i : AngularIndex N) (θ : ℝ × ℝ) : ℝ :=
  Real.sin (angularPhase (angularLabel N i) (angularOffset N i) θ)

theorem continuous_angularCos (N : ℕ) (i : AngularIndex N) : Continuous (angularCos N i) :=
  Real.continuous_cos.comp (continuous_angularPhase _ _)

theorem continuous_angularSin (N : ℕ) (i : AngularIndex N) : Continuous (angularSin N i) :=
  Real.continuous_sin.comp (continuous_angularPhase _ _)

private theorem angular_label_ne_zero {N : ℕ} (hN : 1 ≤ N) (i : AngularIndex N) :
    angularLabel N i ≠ 0 := fun h =>
  (angular_label_snd_pos hN i).ne' (congrArg Prod.snd h)

theorem angularMean_angularCos {N : ℕ} (hN : 1 ≤ N) (i : AngularIndex N) :
    angularMean (angularCos N i) = 0 := by
  unfold angularCos
  rw [angularMean_cos, ite_eq_right (angular_label_ne_zero hN i)]

theorem angularMean_angularSin {N : ℕ} (hN : 1 ≤ N) (i : AngularIndex N) :
    angularMean (angularSin N i) = 0 := by
  unfold angularSin
  rw [angularMean_sin, ite_eq_right (angular_label_ne_zero hN i)]

private theorem angularPhase_add (u v : ℤ × ℤ) (a b : ℝ) (θ : ℝ × ℝ) :
    angularPhase (u + v) (a + b) θ = angularPhase u a θ + angularPhase v b θ := by
  simp only [angularPhase, Prod.fst_add, Prod.snd_add, Int.cast_add]
  ring

private theorem angularPhase_sub (u v : ℤ × ℤ) (a b : ℝ) (θ : ℝ × ℝ) :
    angularPhase (u - v) (a - b) θ = angularPhase u a θ - angularPhase v b θ := by
  simp only [angularPhase, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

/-- Distinct cosine modes are orthogonal, and each has mean square `1/2`. -/
theorem angularMean_angularCos_mul_angularCos {N : ℕ} (hN : 1 ≤ N) (i j : AngularIndex N) :
    angularMean (fun θ => angularCos N i θ * angularCos N j θ) =
      if i = j then 1 / 2 else 0 := by
  let u := angularLabel N i
  let v := angularLabel N j
  let a := angularOffset N i
  let b := angularOffset N j
  let f := fun θ => Real.cos (angularPhase (u + v) (a + b) θ)
  let g := fun θ => Real.cos (angularPhase (u - v) (a - b) θ)
  have hp : (fun θ => 2 * (angularCos N i θ * angularCos N j θ)) = fun θ => f θ + g θ := by
    funext θ
    simpa only [angularCos, f, g, angularPhase_add, angularPhase_sub, mul_assoc] using
      two_cos_mul_cos (angularPhase u a θ) (angularPhase v b θ)
  have hf : Continuous f := Real.continuous_cos.comp (continuous_angularPhase _ _)
  have hg : Continuous g := Real.continuous_cos.comp (continuous_angularPhase _ _)
  have hm := congrArg angularMean hp
  rw [angularMean_const_mul, angularMean_add hf hg] at hm
  have huv : u + v ≠ 0 := fun h =>
    (add_pos (angular_label_snd_pos hN i) (angular_label_snd_pos hN j)).ne'
      (congrArg Prod.snd h)
  have hdiff : u - v = 0 ↔ i = j := sub_eq_zero.trans (angular_label_injective hN).eq_iff
  dsimp only [f, g] at hm
  simp only [angularMean_cos, ite_eq_right huv, hdiff, zero_add] at hm
  by_cases h : i = j
  · subst j
    simp [a, b] at hm ⊢
    linarith only [hm]
  · simp only [ite_eq_right h] at hm ⊢
    linarith only [hm]

private theorem angularMean_sin_phase_add_sub {N : ℕ} (hN : 1 ≤ N) (i j k : AngularIndex N) :
    angularMean (fun θ => Real.sin (angularPhase
      (angularLabel N i + angularLabel N j - angularLabel N k)
      (angularOffset N i + angularOffset N j - angularOffset N k) θ)) =
      -(if angularLabel N i + angularLabel N j = angularLabel N k then (1 : ℝ) else 0) := by
  simp only [angularMean_sin, sub_eq_zero]
  split_ifs with h
  · obtain ⟨hi, hj, hk⟩ := angular_offsets_of_label_add_eq hN h
    simp [hi, hj, hk]
  · simp

private theorem angularMean_sin_phase_sub_sub {N : ℕ} (hN : 1 ≤ N) (i j k : AngularIndex N) :
    angularMean (fun θ => Real.sin (angularPhase
      (angularLabel N i - angularLabel N j - angularLabel N k)
      (angularOffset N i - angularOffset N j - angularOffset N k) θ)) =
      if angularLabel N j + angularLabel N k = angularLabel N i then (1 : ℝ) else 0 := by
  simp only [angularMean_sin, sub_sub, sub_eq_zero]
  by_cases h : angularLabel N j + angularLabel N k = angularLabel N i
  · obtain ⟨hj, hk, hi⟩ := angular_offsets_of_label_add_eq hN h
    rw [ite_eq_left h.symm, ite_eq_left h, hi, hj, hk, zero_add, sub_zero, Real.sin_pi_div_two]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

/-- A sine mode times two cosine modes has a nonzero mean exactly for the signed
sum relations, with the signs determined by the prescribed phase offsets. -/
theorem angularMean_angularSin_mul_angularCos_mul_angularCos {N : ℕ} (hN : 1 ≤ N)
    (i j k : AngularIndex N) :
    angularMean (fun θ => angularSin N i θ * angularCos N j θ * angularCos N k θ) =
      ((if angularLabel N j + angularLabel N k = angularLabel N i then (1 : ℝ) else 0) -
        (if angularLabel N i + angularLabel N j = angularLabel N k then 1 else 0) -
        (if angularLabel N i + angularLabel N k = angularLabel N j then 1 else 0)) / 4 := by
  let u := angularLabel N i
  let v := angularLabel N j
  let w := angularLabel N k
  let a := angularOffset N i
  let b := angularOffset N j
  let c := angularOffset N k
  let f₁ := fun θ => Real.sin (angularPhase (u + v + w) (a + b + c) θ)
  let f₂ := fun θ => Real.sin (angularPhase (u + v - w) (a + b - c) θ)
  let f₃ := fun θ => Real.sin (angularPhase (u - v + w) (a - b + c) θ)
  let f₄ := fun θ => Real.sin (angularPhase (u - v - w) (a - b - c) θ)
  have hp : (fun θ => 4 * (angularSin N i θ * angularCos N j θ * angularCos N k θ)) =
      fun θ => f₁ θ + f₂ θ + f₃ θ + f₄ θ := by
    funext θ
    simpa only [angularSin, angularCos, f₁, f₂, f₃, f₄, angularPhase_add, angularPhase_sub, mul_assoc] using
      four_sin_mul_cos_mul_cos (angularPhase u a θ) (angularPhase v b θ) (angularPhase w c θ)
  have hc₁ : Continuous f₁ := Real.continuous_sin.comp (continuous_angularPhase _ _)
  have hc₂ : Continuous f₂ := Real.continuous_sin.comp (continuous_angularPhase _ _)
  have hc₃ : Continuous f₃ := Real.continuous_sin.comp (continuous_angularPhase _ _)
  have hc₄ : Continuous f₄ := Real.continuous_sin.comp (continuous_angularPhase _ _)
  have hc₁₂ : Continuous fun θ => f₁ θ + f₂ θ := hc₁.add hc₂
  have hc₁₂₃ : Continuous fun θ => f₁ θ + f₂ θ + f₃ θ := hc₁₂.add hc₃
  have hm := congrArg angularMean hp
  rw [angularMean_const_mul, angularMean_add hc₁₂₃ hc₄,
    angularMean_add hc₁₂ hc₃, angularMean_add hc₁ hc₂] at hm
  have h₁ : angularMean f₁ = 0 := by
    dsimp only [f₁]
    rw [angularMean_sin, ite_eq_right (angular_label_add_add_ne_zero hN i j k)]
  have h₃ : angularMean f₃ =
      -(if angularLabel N i + angularLabel N k = angularLabel N j then (1 : ℝ) else 0) := by
    dsimp only [f₃]
    rw [show u - v + w = u + w - v by abel, show a - b + c = a + c - b by ring]
    exact angularMean_sin_phase_add_sub hN i k j
  rw [h₁, show angularMean f₂ = _ from angularMean_sin_phase_add_sub hN i j k, h₃,
    show angularMean f₄ = _ from angularMean_sin_phase_sub_sub hN i j k] at hm
  linarith only [hm]

end NLW
