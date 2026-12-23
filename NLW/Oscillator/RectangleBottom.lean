module

public import NLW.Oscillator.GapBasis
public import NLW.Oscillator.RectanglePaths

import NLW.Oscillator.HillFundamental
import NLW.Oscillator.LinearEvolution
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp

/-! # Bottom-edge transfer for the complex oscillator

When the potential is real along the bottom edge, the real and imaginary
parts of the normalized phase both evolve by the real Hill transfer.
-/

public section

open Set
open scoped Matrix

namespace NLW

/-- The normalized real Hill transfer advances any solution of the normalized
system on a closed interval, starting at its left endpoint. -/
theorem normalized_hill_transfer_mulVec_of_hasDerivAt {u a b : ℝ}
    {W X Z : ℝ → ℝ} (hW : Continuous W) (hu : u ≠ 0) (hab : a ≤ b)
    (hX : ∀ t ∈ Icc a b, HasDerivAt X (u * Z t) t)
    (hZ : ∀ t ∈ Icc a b, HasDerivAt Z (-(u + W t / u) * X t) t) :
    normalizedHillTransfer u hW a b *ᵥ ![X a, Z a] = ![X b, Z b] := by
  let F (t : ℝ) : ℝ × ℝ := (X t, u * Z t)
  let S := hillSolution u hW a (F a)
  have hF (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt F (hillGenerator u (W t) (F t)) t := by
    have hacc : u * (-(u + W t / u) * X t) = -((u ^ 2 + W t) * X t) := by
      field_simp [hu]
    rw [hill_generator_apply]
    exact (hX t ht).prodMk (hacc ▸ (hZ t ht).const_mul u)
  have hFS : EqOn F S (Icc a b) :=
    eqOn_of_hasDerivWithinAt_affine_ode (g := fun _ => 0)
      (continuous_hill_generator u hW).continuousOn ⟨le_rfl, hab⟩
      (fun t ht => by simpa only [add_zero] using (hF t ht).hasDerivWithinAt)
      (fun t _ => by
        simpa only [add_zero] using (hasDerivAt_hillSolution hW (F a) t).hasDerivWithinAt)
      (hill_solution_initial hW (F a)).symm
  have hSb : F b = S b := hFS (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  calc
    _ = ![(S b).1, (S b).2 / u] := normalized_hill_transfer_mulVec hW (X a, Z a)
    _ = _ := by
      rw [← hSb]
      simp only [F, mul_div_cancel_left₀ _ hu]

/-- The two complex coordinates at the right end of a real bottom edge,
written using the entries of the normalized Hill transfer. -/
theorem rectangle_bottom_eq_entries {u a b : ℝ} {V : ℂ → ℂ} {W : ℝ → ℝ}
    {Y : ℂ → ℂ × ℂ} (hu : 0 < u) (hab : a ≤ b) (hW : Continuous W)
    (hV : ∀ t ∈ Icc a b, V (t : ℂ) = (W t : ℂ))
    (hY : ∀ t ∈ Icc a b, HasDerivAt Y
      (rectangleGenerator u (V (t : ℂ)) (Y (t : ℂ))) (t : ℂ)) :
    let M := normalizedHillTransfer u hW a b
    Y (b : ℂ) =
      ((M 0 0 : ℂ) * (Y (a : ℂ)).1 + (M 0 1 : ℂ) * (Y (a : ℂ)).2,
       (M 1 0 : ℂ) * (Y (a : ℂ)).1 + (M 1 1 : ℂ) * (Y (a : ℂ)).2) := by
  let M := normalizedHillTransfer u hW a b
  have haxis (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun s : ℝ => Y (s : ℂ))
        ((u • (Y (t : ℂ)).2), (-(u + W t / u) • (Y (t : ℂ)).1)) t := by
    have hc := hasDerivAt_rectangle_horizontal (h := 0) (x := t) (V := V) (Y := Y)
      (by simpa only [Complex.ofReal_zero, zero_mul, add_zero] using hY t ht)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, hV t ht, rectangleGenerator_apply] at hc
    simpa only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_div]
      using hc
  have hrow (p : ℂ →L[ℝ] ℝ) (i : Fin 2) :
      p (![ (Y (b : ℂ)).1, (Y (b : ℂ)).2 ] i) =
        p ((M i 0 : ℂ) * (Y (a : ℂ)).1 + (M i 1 : ℂ) * (Y (a : ℂ)).2) := by
    have hP := normalized_hill_transfer_mulVec_of_hasDerivAt
      (X := fun t => p (Y (t : ℂ)).1) (Z := fun t => p (Y (t : ℂ)).2) hW hu.ne' hab
      (fun t ht => by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', map_smul, smul_eq_mul] using
          (p.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt t (haxis t ht))
      (fun t ht => by
        simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd', map_smul, smul_eq_mul] using
          (p.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt t (haxis t ht))
    have hi := congrFun hP i
    rw [← Complex.real_smul, ← Complex.real_smul, map_add, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    have hp (j : Fin 2) :
        p (![ (Y (b : ℂ)).1, (Y (b : ℂ)).2 ] j) =
          ![p (Y (b : ℂ)).1, p (Y (b : ℂ)).2] j := by
      refine Fin.cases rfl ?_ j
      intro k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      rfl
    rw [hp]
    simpa only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using hi.symm
  exact Prod.ext (Complex.ext (hrow Complex.reCLM 0) (hrow Complex.imCLM 0))
    (Complex.ext (hrow Complex.reCLM 1) (hrow Complex.imCLM 1))

/-- Across the bottom edge from `-T` to `T`, the normalized Hill transfer mapped
to complex entries advances both coordinates of the complex oscillator. -/
theorem rectangle_bottom_eq_normalized_hill_transfer_mulVec {u T : ℝ}
    {V : ℂ → ℂ} {W : ℝ → ℝ} {Y : ℂ → ℂ × ℂ}
    (hu : 0 < u) (hT : 0 ≤ T) (hW : Continuous W)
    (hV : ∀ t ∈ Icc (-T) T, V (t : ℂ) = (W t : ℂ))
    (hY : ∀ t ∈ Icc (-T) T, HasDerivAt Y
      (rectangleGenerator u (V (t : ℂ)) (Y (t : ℂ))) (t : ℂ)) :
    let z := Y ((-T : ℝ) : ℂ)
    let w := Y (T : ℂ)
    ![w.1, w.2] = (normalizedHillTransfer u hW (-T) T).map Complex.ofReal *ᵥ ![z.1, z.2] := by
  have h := rectangle_bottom_eq_entries hu (neg_le_self hT) hW hV hY
  dsimp only at h ⊢
  apply funext
  rw [Fin.forall_fin_two]
  exact ⟨by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using congrArg Prod.fst h,
    by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] using congrArg Prod.snd h⟩

end NLW
