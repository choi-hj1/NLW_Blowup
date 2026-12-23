module

public import NLW.Radial.PrincipalSmallWeight
public import NLW.Radial.PrincipalSmallRotation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The angular derivative of the ball weight divided by the interface density

(5.29), and step 4 of the proof of Proposition 5.7 (the interface). With `θ = exp (-2 (1 - ε ^ 3)
(ξc - s))` the quotient of the interface densities at the radii `s` and `ξc` is `(θ + (1 - θ)
ρ_c)⁻¹`. Its derivative along a scaled rotation is therefore at most a fixed multiple of the
logarithmic gradient of `ρ_c`, and `t / ρ_c` is Lipschitz along the scaled rotations with constant
`9 ε ^ 2 Λ`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

private theorem ratio_eq {ε s ξc : ℝ} (N : ℕ) (y ystar : Space) :
    ballInterfaceRho ε N s y ystar / ballInterfaceRho ε N ξc y ystar =
      (Real.exp (-(2 * ((1 - ε ^ 3) * (ξc - s)))) +
        (1 - Real.exp (-(2 * ((1 - ε ^ 3) * (ξc - s))))) * ballInterfaceRho ε N ξc y ystar)⁻¹ := by
  let θ := Real.exp (-(2 * ((1 - ε ^ 3) * (ξc - s))))
  let Hc := (ε ^ N * Real.exp ((1 - ε ^ 3) * ξc)) ^ 2 * ‖y - ystar‖ ^ 2
  have hHc : 0 ≤ Hc := by positivity
  have hθ : 0 < θ := Real.exp_pos _
  have hs : (ε ^ N * Real.exp ((1 - ε ^ 3) * s)) ^ 2 * ‖y - ystar‖ ^ 2 = θ * Hc := by
    have he : Real.exp ((1 - ε ^ 3) * s) ^ 2 = θ * Real.exp ((1 - ε ^ 3) * ξc) ^ 2 := by
      rw [pow_two, pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      _ = (ε ^ N) ^ 2 * Real.exp ((1 - ε ^ 3) * s) ^ 2 * ‖y - ystar‖ ^ 2 := by ring
      _ = _ := by
        rw [he]
        simp only [Hc]
        ring
  change (1 + (ε ^ N * Real.exp ((1 - ε ^ 3) * s)) ^ 2 * ‖y - ystar‖ ^ 2)⁻¹ / (1 + Hc)⁻¹ =
    (θ + (1 - θ) * (1 + Hc)⁻¹)⁻¹
  rw [hs]
  have h₁ : (1 + Hc) ≠ 0 := by positivity
  have h₂ : (1 + θ * Hc) ≠ 0 := by positivity
  have h₃ : θ + (1 - θ) * (1 + Hc)⁻¹ = (1 + θ * Hc) / (1 + Hc) := by
    field_simp
    ring
  rw [h₃, inv_div, div_inv_eq_mul]
  ring

private theorem theta_mem {ε s ξc : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hs : s ≤ ξc)
    (hd : ξc - s ≤ 1 / 2) : Real.exp (-(2 * ((1 - ε ^ 3) * (ξc - s)))) ∈ Icc (1 / 3) 1 := by
  have h₃ : ε ^ 3 ≤ 1 := pow_le_one₀ hε hε₁
  have h₃' := pow_nonneg hε 3
  have hd₀ := sub_nonneg.2 hs
  have h₁ : 0 ≤ (1 - ε ^ 3) * (ξc - s) := mul_nonneg (sub_nonneg.2 h₃) hd₀
  have h₂ : (1 - ε ^ 3) * (ξc - s) ≤ 1 / 2 :=
    (mul_le_of_le_one_left hd₀ (sub_le_self 1 h₃')).trans hd
  refine ⟨?_, Real.exp_le_one_iff.2 (by linarith only [h₁])⟩
  have h3 : Real.exp 1 ≤ 3 := by
    have h := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1) (by rw [abs_one]))).2
    linarith only [h]
  have h4 : Real.exp (-1) ≤ Real.exp (-(2 * ((1 - ε ^ 3) * (ξc - s)))) :=
    Real.exp_le_exp.2 (by linarith only [h₂])
  refine le_trans ?_ h4
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos 1) h3

private theorem abs_affine_inv_deriv_le {θ g g' Λ : ℝ} (hθ : θ ∈ Icc (1 / 3) 1) (hg : 0 < g)
    (hg' : |g'| ≤ 2 * Λ * g) (hΛ : 0 ≤ Λ) :
    |-((1 - θ) * g') / (θ + (1 - θ) * g) ^ 2| ≤ 6 * Λ := by
  have h₁ : 0 ≤ 1 - θ := sub_nonneg.2 hθ.2
  have h₂ : 0 ≤ (1 - θ) * g := mul_nonneg h₁ hg.le
  have hθ₀ : 1 / 3 ≤ θ := hθ.1
  have hden : 1 / 3 ≤ θ + (1 - θ) * g := by linarith only [h₂, hθ₀]
  have hpos : 0 < θ + (1 - θ) * g := by linarith only [hden]
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg h₁, abs_of_pos (pow_pos hpos 2),
    div_le_iff₀ (pow_pos hpos 2)]
  have h₃ : (1 - θ) * |g'| ≤ 2 * Λ * (θ + (1 - θ) * g) := by
    have h := mul_le_mul_of_nonneg_left hg' h₁
    have h' := mul_nonneg hΛ (by linarith only [hθ₀] : 0 ≤ θ)
    linarith only [h, h']
  have h₄ : θ + (1 - θ) * g ≤ 3 * (θ + (1 - θ) * g) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hden hpos.le
    linarith only [h]
  refine h₃.trans ((mul_le_mul_of_nonneg_left h₄ (by positivity)).trans_eq ?_)
  ring

/-- The quotient of two interface densities at distance at most one half is
Lipschitz along the scaled rotations, with a constant given by the logarithmic
gradient of the density at the interface. -/
theorem abs_ballInterfaceRho_div_rotation_sub_le {ε s ξc S Λ : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hs : s ≤ ξc) (hd : ξc - s ≤ 1 / 2) (N : ℕ) (ystar : Space)
    (hΛ : ∀ y : UnitSphere,
      ‖outerLogWeightGradient S (fun z => ballInterfaceRho (E := Space) ε N ξc z ystar) y‖ ≤ Λ)
    (hsmooth : ContDiff ℝ ∞ fun z : Space => ballInterfaceRho (E := Space) ε N ξc z ystar)
    (w : SmallVector) (t : ℝ) (y : UnitSphere) :
    |ballInterfaceRho (E := Space) ε N s ((smallExpFlow S w).map t y) ystar /
        ballInterfaceRho (E := Space) ε N ξc ((smallExpFlow S w).map t y) ystar -
      ballInterfaceRho (E := Space) ε N s y ystar / ballInterfaceRho (E := Space) ε N ξc y ystar| ≤
        18 * Λ * |t| := by
  let g : Space → ℝ := fun z => ballInterfaceRho (E := Space) ε N ξc z ystar
  have hpos (z : Space) : 0 < g z := by
    simp only [g, ballInterfaceRho]
    positivity
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans (hΛ y)
  let θ := Real.exp (-(2 * ((1 - ε ^ 3) * (ξc - s))))
  have hθ : θ ∈ Icc (1 / 3) 1 := theta_mem hε hε₁ hs hd
  have hden (z : Space) : 0 < θ + (1 - θ) * g z :=
    add_pos_of_pos_of_nonneg ((by norm_num : (0 : ℝ) < 1 / 3).trans_le hθ.1)
      (mul_nonneg (sub_nonneg.2 hθ.2) (hpos z).le)
  let φ : ℝ → ℝ := fun t => (θ + (1 - θ) * g ((smallExpFlow S w).map t y))⁻¹
  let D : UnitSphere → ℝ := fun z =>
    ∑ k : Fin 3, (w : Space) (k + 2) * scaledAngularWord S [(k, k + 1)] g z
  have hφ (t : ℝ) : HasDerivAt φ (-((1 - θ) * D ((smallExpFlow S w).map t y)) / (θ + (1 - θ) * g ((smallExpFlow S w).map t y)) ^ 2)
      t :=
    (((hasDerivAt_smallExpFlow S hsmooth w y t).const_mul (1 - θ)).const_add θ).inv (hden _).ne'
  have hword (z : UnitSphere) : |D z| ≤ 2 * (3 * Λ) * g z := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (2 * Λ * g z)
      fun k _ => ?_).trans_eq ?_)
    · have h := ((smallOuterGeometry S (0 : ℝ × ℝ) hsmooth hpos hΛ).bounded (some (some k))).2
        ((0 : ℝ), ((0 : OuterTorus), z))
      change |(2 * g z)⁻¹ * scaledAngularWord S [(k, k + 1)] g z| ≤ Λ at h
      rw [abs_mul, abs_of_pos (inv_pos.2 (mul_pos two_pos (hpos z))),
        inv_mul_le_iff₀ (mul_pos two_pos (hpos z))] at h
      rw [abs_mul]
      have hw : |(w : Space) (k + 2)| ≤ 1 :=
        (PiLp.norm_apply_le (w : Space) (k + 2)).trans (mem_closedBall_zero_iff.1 w.2)
      exact ((mul_le_of_le_one_left (abs_nonneg _) hw).trans h).trans_eq (by ring)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (s := univ) (x := 0)
    (y := t) (C := 6 * (3 * Λ)) (fun t _ => (hφ t).hasDerivWithinAt)
    (fun t _ => abs_affine_inv_deriv_le hθ (hpos _) (hword _) (by positivity)) convex_univ (mem_univ _)
    (mem_univ _)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hb
  have h₀ : φ 0 = ballInterfaceRho (E := Space) ε N s y ystar / ballInterfaceRho (E := Space) ε N ξc y ystar := by
    simp only [φ, (smallExpFlow S w).map_zero]
    exact (ratio_eq N y ystar).symm
  have h₁ : φ t = ballInterfaceRho (E := Space) ε N s ((smallExpFlow S w).map t y) ystar /
      ballInterfaceRho (E := Space) ε N ξc ((smallExpFlow S w).map t y) ystar :=
    (ratio_eq N _ ystar).symm
  rw [h₀, h₁] at hb
  exact hb.trans_eq (by ring)

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ}

local notation "γ" => joinedClockRate ε (radialConjugationB α) ξ (fun s => radialA α (v (ξ s)))

/-- On the overlap the quotient `t / ρ_c` is Lipschitz along the scaled rotations
with constant `9 ε ^ 2 Λ`. -/
theorem abs_localizedBallWeight_div_rotation_sub_le
    (h : IsActualRadialClock ε ℓ α a₀ Cρ v ξ q rc) (hψ : IsBallAngularCutoff ψ) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) {r S Λ : ℝ} (hr : r ≤ rc) (hξ : 2 ≤ ξ r) (hd : ξ rc - ξ r ≤ 1 / 2) (N : ℕ)
    (ystar : UnitSphere) (hΛ : ∀ y : UnitSphere,
      ‖outerLogWeightGradient S (fun z => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar) y‖ ≤ Λ)
    (hsmooth : ContDiff ℝ ∞ fun z : Space => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar)
    (w : SmallVector) (t : ℝ) (y : UnitSphere) :
    |localizedBallWeight ε rc N ψ ξ γ ystar r ((smallExpFlow S w).map t y) /
        ballInterfaceRho (E := Space) ε N (ξ rc) ((smallExpFlow S w).map t y) ystar -
      localizedBallWeight ε rc N ψ ξ γ ystar r y / ballInterfaceRho (E := Space) ε N (ξ rc) y ystar| ≤
        9 * ε ^ 2 * Λ * |t| := by
  obtain ⟨hc, hc'⟩ := smallWeight_scale_le hε hε₁
  have he := smallWeight_exp_le h hε hε₁ hr (by linarith only [hξ])
  have he₀ := Real.exp_pos (-(∫ u in r..rc, γ u))
  have heq (y : Space) : localizedBallWeight ε rc N ψ ξ γ ystar r y /
      ballInterfaceRho (E := Space) ε N (ξ rc) y ystar = (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 *
        Real.exp (-(∫ u in r..rc, γ u))) *
          (ballInterfaceRho (E := Space) ε N (ξ r) y ystar / ballInterfaceRho (E := Space) ε N (ξ rc) y ystar) := by
    rw [localizedBallWeight_eq_interface hψ hξ]
    ring
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans (hΛ y)
  rw [heq, heq, ← mul_sub, abs_mul, abs_of_pos (mul_pos hc he₀)]
  have h₁ := abs_ballInterfaceRho_div_rotation_sub_le hε.le hε₁ (h.strictMono.monotone hr) hd N
    ystar hΛ hsmooth w t y
  have h₂ : ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2 * Real.exp (-(∫ u in r..rc, γ u)) ≤ ε ^ 2 / 2 :=
    (mul_le_of_le_one_right hc.le he).trans hc'
  refine (mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end NLW
