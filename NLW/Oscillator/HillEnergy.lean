module

public import NLW.Oscillator.HillFundamental
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform energy bounds for Hill evolution

Scaling the velocity by the frequency makes the free generator skew-symmetric.
The energy derivative contains only the potential, which gives the same
exponential bound in either time direction.
-/

public section

open Set
open scoped Matrix

namespace NLW

variable {W : ℝ → ℝ} {k κ a b s t M : ℝ}

/-- The squared Euclidean norm of a Hill phase in coordinates `(X, X'/k)`. -/
@[expose] noncomputable def hillScaledEnergy (k : ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 + (p.2 / k) ^ 2

/-- The free rotation cancels from the derivative of the scaled energy. -/
theorem hasDerivAt_hillScaledEnergy (hW : Continuous W) (hk : k ≠ 0) (p : ℝ × ℝ) :
    HasDerivAt (fun r => hillScaledEnergy k (hillSolution k hW s p r))
      (-(2 * (W t / k) * (hillSolution k hW s p t).1 * ((hillSolution k hW s p t).2 / k))) t := by
  have hx := hasDerivAt_hillPosition (u := k) (a := s) hW p t
  have hv := (hasDerivAt_hillVelocity (u := k) (a := s) hW p t).div_const k
  refine ((hx.pow 2).add (hv.pow 2)).congr_deriv ?_
  dsimp [hillPosition, hillVelocity]
  field_simp [hk]
  ring

/-- The potential controls the absolute derivative of the squared scaled norm. -/
theorem abs_deriv_hillScaledEnergy_le (hW : Continuous W) (hk : 0 < k) (p : ℝ × ℝ) :
    |deriv (fun r => hillScaledEnergy k (hillSolution k hW s p r)) t| ≤
      2 * (|W t| / k) * hillScaledEnergy k (hillSolution k hW s p t) := by
  rw [(hasDerivAt_hillScaledEnergy hW hk.ne' p).deriv]
  let x := (hillSolution k hW s p t).1
  let y := (hillSolution k hW s p t).2 / k
  change |-(2 * (W t / k) * x * y)| ≤ 2 * (|W t| / k) * (x ^ 2 + y ^ 2)
  have hxy : |x * y| ≤ x ^ 2 + y ^ 2 := by
    apply abs_le.mpr
    constructor
    · nlinarith only [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    · nlinarith only [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]
  rw [abs_neg, mul_assoc (2 * (W t / k)) x y, abs_mul, abs_mul (2 : ℝ),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 from zero_le_two), abs_div, abs_of_pos hk]
  exact mul_le_mul_of_nonneg_left hxy (mul_nonneg zero_le_two (div_nonneg (abs_nonneg _) hk.le))

private theorem le_mul_exp_of_abs_deriv_le {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ r ∈ Icc a b, |deriv f r| ≤ M * f r) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    f t ≤ Real.exp (M * |t - s|) * f s := by
  have hweighted (d r : ℝ) :
      HasDerivAt (fun z => Real.exp (d * (z - s)) * f z)
        (Real.exp (d * (r - s)) * (d * f r + deriv f r)) r := by
    have hd := (((hasDerivAt_id r).sub_const s).const_mul d).exp
    refine (hd.mul (hf r).hasDerivAt).congr_deriv ?_
    dsimp only [id]
    ring
  rcases le_total s t with hst | hts
  · have hanti : AntitoneOn (fun r => Real.exp (-M * (r - s)) * f r) (Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
      · exact (continuous_iff_continuousAt.mpr fun r => (hweighted (-M) r).continuousAt).continuousOn
      · exact fun r _ => (hweighted (-M) r).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [(hweighted (-M) r).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
          have hr' := (abs_le.mp (h r (interior_subset hr))).2
          linarith only [hr'])
    have hst' := hanti hs ht hst
    dsimp only at hst'
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hst'
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    calc
      f t = Real.exp (M * (t - s)) * (Real.exp (-M * (t - s)) * f t) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp only [neg_mul, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (M * (t - s)) * f s :=
        mul_le_mul_of_nonneg_left hst' (Real.exp_pos _).le
  · have hmono : MonotoneOn (fun r => Real.exp (M * (r - s)) * f r) (Icc a b) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      · exact (continuous_iff_continuousAt.mpr fun r => (hweighted M r).continuousAt).continuousOn
      · exact fun r _ => (hweighted M r).differentiableAt.differentiableWithinAt
      · intro r hr
        rw [(hweighted M r).deriv]
        exact mul_nonneg (Real.exp_pos _).le (by
          have hr' := (abs_le.mp (h r (interior_subset hr))).1
          linarith only [hr'])
    have hts' := hmono ht hs hts
    dsimp only at hts'
    rw [sub_self, mul_zero, Real.exp_zero, one_mul] at hts'
    rw [abs_of_nonpos (sub_nonpos.mpr hts)]
    calc
      f t = Real.exp (M * -(t - s)) * (Real.exp (M * (t - s)) * f t) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp only [mul_neg, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (M * -(t - s)) * f s :=
        mul_le_mul_of_nonneg_left hts' (Real.exp_pos _).le

/-- Between any two points of the interval, the squared scaled norm grows
by at most the exponential factor for the distance traveled. -/
theorem hill_scaled_energy_le_of_bound (hW : Continuous W) (hκ : 0 < κ) (hk : κ ≤ k)
    (hM : ∀ r ∈ Icc a b, |W r| ≤ M) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (p : ℝ × ℝ) :
    hillScaledEnergy k (hillSolution k hW s p t) ≤
      Real.exp (2 * (M / κ) * |t - s|) * hillScaledEnergy k p := by
  have hk' := hκ.trans_le hk
  have hM₀ := (abs_nonneg (W s)).trans (hM s hs)
  have h := le_mul_exp_of_abs_deriv_le
    (f := fun r => hillScaledEnergy k (hillSolution k hW s p r))
    (M := 2 * (M / κ))
    (fun r => (hasDerivAt_hillScaledEnergy (t := r) hW hk'.ne' p).differentiableAt)
    (fun r hr => (abs_deriv_hillScaledEnergy_le (t := r) hW hk' p).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((div_le_div_of_nonneg_right (hM r hr) hk'.le).trans
            (div_le_div_of_nonneg_left hM₀ hκ hk))
          zero_le_two)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))) hs ht
  simpa only [hill_solution_initial] using h

/-- The supremum of the absolute potential on the closed interval. -/
@[expose] noncomputable def hillPotentialSup (W : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun r => |W r|) '' Icc a b)

/-- The interval supremum bounds every value of the absolute potential. -/
theorem abs_le_hillPotentialSup (hW : Continuous W) (ht : t ∈ Icc a b) :
    |W t| ≤ hillPotentialSup W a b :=
  le_csSup (isCompact_Icc.bddAbove_image hW.abs.continuousOn) (mem_image_of_mem _ ht)

/-- The fundamental matrix in coordinates `(X, X'/k)`, obtained from the
position-velocity fundamental matrix by scaling the initial and final phases. -/
@[expose] noncomputable def hillScaledFundamentalMatrix (k : ℝ) {W : ℝ → ℝ}
    (hW : Continuous W) (s t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let A := hillFundamentalMatrix k hW s t
  !![A 0 0, k * A 0 1; A 1 0 / k, A 1 1]

/-- The scaled matrix sends normalized initial data to the normalized Hill phase. -/
theorem hill_scaled_fundamental_matrix_mulVec (hW : Continuous W) (hk : k ≠ 0)
    (z : Fin 2 → ℝ) :
    hillScaledFundamentalMatrix k hW s t *ᵥ z =
      ![(hillSolution k hW s (z 0, k * z 1) t).1,
        (hillSolution k hW s (z 0, k * z 1) t).2 / k] := by
  have h := hill_fundamental_matrix_mulVec (u := k) (a := s) hW (z 0, k * z 1) t
  funext i
  fin_cases i
  · change (hillScaledFundamentalMatrix k hW s t *ᵥ z) 0 =
      (hillSolution k hW s (z 0, k * z 1) t).1
    have h₀ := congrFun h (0 : Fin 2)
    simp only [hillScaledFundamentalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ ⊢
    rw [← h₀]
    ring
  · change (hillScaledFundamentalMatrix k hW s t *ᵥ z) 1 =
      (hillSolution k hW s (z 0, k * z 1) t).2 / k
    have h₁ := congrFun h (1 : Fin 2)
    simp only [hillScaledFundamentalMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h₁ ⊢
    rw [← h₁]
    field_simp [hk]

/-- Reversing the endpoints gives the inverse of the scaled fundamental matrix. -/
theorem inv_hill_scaled_fundamental_matrix (hW : Continuous W) (hk : k ≠ 0) :
    (hillScaledFundamentalMatrix k hW s t)⁻¹ = hillScaledFundamentalMatrix k hW t s := by
  apply Matrix.inv_eq_left_inv
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [← Matrix.mulVec_mulVec, hill_scaled_fundamental_matrix_mulVec hW hk,
    hill_scaled_fundamental_matrix_mulVec hW hk, Matrix.one_mulVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ hk, Prod.eta,
    hill_solution_round_trip, mul_div_cancel_left₀ _ hk]
  funext i
  fin_cases i <;> rfl

private theorem norm_sq_toLp_fin_two (z : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- For any two times in the interval, the squared Euclidean norm
of the scaled evolution has a common bound for all frequencies at least `κ`. -/
theorem hill_scaled_fundamental_matrix_norm_sq_le (hW : Continuous W)
    (hκ : 0 < κ) (hk : κ ≤ k) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (z : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (hillScaledFundamentalMatrix k hW s t *ᵥ z)‖ ^ 2 ≤
      Real.exp (2 * (hillPotentialSup W a b / κ * (b - a))) * ‖WithLp.toLp 2 z‖ ^ 2 := by
  have hk' := (hκ.trans_le hk).ne'
  have hM := (abs_nonneg (W s)).trans (abs_le_hillPotentialSup hW hs)
  have hlength : |t - s| ≤ b - a := by
    have ⟨has, hsb⟩ := hs
    have ⟨hat, htb⟩ := ht
    exact abs_le.mpr ⟨by linarith only [hat, hsb], by linarith only [has, htb]⟩
  rw [hill_scaled_fundamental_matrix_mulVec hW hk', norm_sq_toLp_fin_two, norm_sq_toLp_fin_two]
  change hillScaledEnergy k (hillSolution k hW s (z 0, k * z 1) t) ≤ _
  calc
    _ ≤ Real.exp (2 * (hillPotentialSup W a b / κ) * |t - s|) *
        hillScaledEnergy k (z 0, k * z 1) :=
      hill_scaled_energy_le_of_bound hW hκ hk (fun _ => abs_le_hillPotentialSup hW) hs ht _
    _ ≤ _ := by
      rw [hillScaledEnergy, Prod.fst, Prod.snd, mul_div_cancel_left₀ _ hk']
      apply mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlength (div_nonneg hM hκ.le)) zero_le_two

/-- The scaled evolution in either time direction grows the Euclidean norm
by at most the exponential of the interval length times the scaled potential bound. -/
theorem hill_scaled_fundamental_matrix_norm_le (hW : Continuous W)
    (hκ : 0 < κ) (hk : κ ≤ k) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (z : Fin 2 → ℝ) :
    ‖WithLp.toLp 2 (hillScaledFundamentalMatrix k hW s t *ᵥ z)‖ ≤
      Real.exp (hillPotentialSup W a b / κ * (b - a)) * ‖WithLp.toLp 2 z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), mul_pow, pow_two (Real.exp _),
    ← Real.exp_add, ← two_mul]
  exact hill_scaled_fundamental_matrix_norm_sq_le hW hκ hk hs ht z

/-- The Euclidean operator norm of the scaled transfer obeys the same
bound for forward and backward evolution. -/
theorem hill_scaled_fundamental_matrix_opNorm_le (hW : Continuous W)
    (hκ : 0 < κ) (hk : κ ≤ k) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖(Matrix.toEuclideanLin (hillScaledFundamentalMatrix k hW s t)).toContinuousLinearMap‖ ≤
      Real.exp (hillPotentialSup W a b / κ * (b - a)) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le
  intro z
  exact hill_scaled_fundamental_matrix_norm_le hW hκ hk hs ht (WithLp.ofLp z)

/-- Every entry, forward or backward, is bounded by the same exponential factor. -/
theorem abs_hill_scaled_fundamental_matrix_apply_le (hW : Continuous W)
    (hκ : 0 < κ) (hk : κ ≤ k) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (i j : Fin 2) :
    |hillScaledFundamentalMatrix k hW s t i j| ≤
      Real.exp (hillPotentialSup W a b / κ * (b - a)) := by
  let e : EuclideanSpace ℝ (Fin 2) := PiLp.single 2 j 1
  have he : ‖e‖ = 1 := (PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) j (1 : ℝ)).trans norm_one
  have h := hill_scaled_fundamental_matrix_norm_le hW hκ hk hs ht (WithLp.ofLp e)
  rw [WithLp.toLp_ofLp, he, mul_one] at h
  have hcol : WithLp.ofLp e = Pi.single j 1 := rfl
  rw [hcol, Matrix.mulVec_single_one] at h
  exact (PiLp.norm_apply_le (WithLp.toLp 2 ((hillScaledFundamentalMatrix k hW s t).col j)) i).trans h

end NLW
