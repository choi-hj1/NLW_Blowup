module

public import NLW.Oscillator.GapBasis
public import NLW.Oscillator.FreeTransfer

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The monodromy perturbation at an integer gap center

The center matrix differs from its signed identity by at most twice the
reflected amplitude in the maximum norm. At a real endpoint, extracting the
reflected free coefficient from scaled position and velocity costs at most one
in that same norm.
-/

public section

open scoped Matrix

namespace NLW

/-- The diagonal correction at a gap center is bounded by the reflected amplitude. -/
theorem sqrt_one_add_sq_sub_one_le {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt (1 + r ^ 2) - 1 ≤ r := by
  apply sub_le_iff_le_add'.mpr
  apply (Real.sqrt_le_left (add_nonneg zero_le_one hr)).2
  nlinarith only [hr]

/-- The complexification of a real gap-center matrix differs from its signed
identity by at most twice the modulus of the reflected amplitude in the maximum norm. -/
theorem norm_gap_center_sub_signed_id_mulVec_le {M : Matrix (Fin 2) (Fin 2) ℝ}
    (n : ℕ) (b : ℂ)
    (hM : M = !![(-1 : ℝ) ^ n * Real.sqrt (1 + ‖b‖ ^ 2), b.im;
                  b.im, (-1 : ℝ) ^ n * Real.sqrt (1 + ‖b‖ ^ 2)])
    (z : Fin 2 → ℂ) :
    ‖(M.map Complex.ofReal - (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ z‖
      ≤ 2 * ‖b‖ * ‖z‖ := by
  let d : ℝ := Real.sqrt (1 + ‖b‖ ^ 2) - 1
  have hd : 0 ≤ d :=
    sub_nonneg.mpr (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg ‖b‖)))
  have hd' : ‖(-1 : ℂ) ^ n * (d : ℂ)‖ ≤ ‖b‖ := by
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hd]
    exact sqrt_one_add_sq_sub_one_le (norm_nonneg b)
  have hb : ‖(b.im : ℂ)‖ ≤ ‖b‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Complex.abs_im_le_norm b
  have hrow (i j : Fin 2) :
      ‖((-1 : ℂ) ^ n * (d : ℂ)) * z i + (b.im : ℂ) * z j‖ ≤ 2 * ‖b‖ * ‖z‖ := by
    calc
      _ ≤ ‖((-1 : ℂ) ^ n * (d : ℂ)) * z i‖ + ‖(b.im : ℂ) * z j‖ := norm_add_le _ _
      _ ≤ ‖b‖ * ‖z‖ + ‖b‖ * ‖z‖ := by
        simp only [norm_mul] at hd' ⊢
        exact add_le_add
          (mul_le_mul hd' (norm_le_pi_norm z i) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hb (norm_le_pi_norm z j) (norm_nonneg _) (norm_nonneg _))
      _ = _ := by rw [two_mul, add_mul]
  have hdiff :
      M.map Complex.ofReal - (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        !![(-1 : ℂ) ^ n * (d : ℂ), (b.im : ℂ);
           (b.im : ℂ), (-1 : ℂ) ^ n * (d : ℂ)] := by
    rw [hM]
    apply Matrix.ext
    simp only [Fin.forall_fin_two, Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Matrix.one_apply, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ite_true, ite_false,
      mul_zero, sub_zero, mul_one, d, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, mul_sub_one, and_self]
  rw [hdiff]
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg b)) (norm_nonneg z))).2
  simp only [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨hrow 0 1, by simpa only [add_comm] using hrow 1 0⟩

/-- The actual period transfer of the even pulse satisfies the center perturbation bound
in scaled position and velocity coordinates. -/
theorem norm_pulse_period_transfer_sub_signed_id_mulVec_le {p : ℕ} {P : ℝ → ℝ}
    {η u φ : ℝ} {n : ℕ} (hp : 1 < p) (hη : 0 < η) (hP : Continuous P)
    (hleft : P (-(Real.pi / 2)) = 0) (hright : P (Real.pi / 2) = 0)
    (hu : u ≠ 0) (heven : Function.Even P)
    (hphase : let A := transferA u (pulseHillTransfer u hp hη hP hleft hright)
      A = (‖A‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
    (hcenter : η * u + φ / Real.pi = n) (z : Fin 2 → ℂ) :
    let B := transferB u (pulseHillTransfer u hp hη hP hleft hright)
    ‖((pulsePeriodTransfer hp hη hP hleft hright u).map Complex.ofReal -
      (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ z‖ ≤ 2 * ‖B‖ * ‖z‖ :=
  norm_gap_center_sub_signed_id_mulVec_le n _
    (pulse_period_transfer_at_center hp hη hP hleft hright hu heven hphase hcenter) z

/-- For the actual oscillator, the integer phase equation implies the same bound
on the angle-period transfer acting on complex data. -/
theorem norm_oscillator_period_transfer_sub_signed_id_mulVec_le
    {p : ℕ} {P v : ℝ → ℝ} {η k : ℝ} {n : ℕ}
    (hodd : Odd p) (hp : 1 < p) (hη : 0 < η)
    (hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    (hdP : ∀ t, HasDerivAt P (v t) t) (hdv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP₀ : 0 < P 0) (hv₀ : v 0 = 0)
    (hleast : IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi))
    (hk : 0 < k)
    (hcenter :
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
      let hends := oscillator_zero_at_quarter_period_endpoints hodd hp hη hscale
        hdP hdv hP₀ hv₀ hleast
      let A := fun u => transferA u (pulseHillTransfer u hp hη hPc hends.1 hends.2)
      k + phaseArgument A (k / η) / Real.pi = n) (z : Fin 2 → ℂ) :
    let hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hdP t).continuousAt
    let hends := oscillator_zero_at_quarter_period_endpoints hodd hp hη hscale
      hdP hdv hP₀ hv₀ hleast
    let hV : Continuous (fun t => (p : ℝ) * P t ^ (p - 1)) :=
      continuous_const.mul (hPc.pow _)
    let u := k / η
    let B := transferB u (pulseHillTransfer u hp hη hPc hends.1 hends.2)
    ‖((normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)).map Complex.ofReal -
      (-1 : ℂ) ^ n • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ z‖ ≤ 2 * ‖B‖ * ‖z‖ :=
  norm_gap_center_sub_signed_id_mulVec_le n _
    (oscillator_period_transfer_at_phase_center hodd hp hη hscale hdP hdv hP₀ hv₀
      hleast hk hcenter) z

/-- The matrix coordinates and the product coordinates used for vertical transport
have the same maximum norm. -/
theorem norm_phase_vector_eq_norm_pair (z : ℂ × ℂ) :
    ‖(![z.1, z.2] : Fin 2 → ℂ)‖ = ‖z‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2
    simpa only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one] using
      And.intro (norm_fst_le z) (norm_snd_le z)
  · rw [Prod.norm_def]
    exact max_le (norm_le_pi_norm ![z.1, z.2] 0) (norm_le_pi_norm ![z.1, z.2] 1)

/-- The forward datum at the left endpoint has unit maximum norm. -/
theorem norm_forward_left_data (u T : ℝ) :
    let a := Complex.exp (-((u * T : ℝ) : ℂ) * Complex.I)
    ‖(a, Complex.I * a)‖ = 1 := by
  dsimp only
  rw [Prod.norm_def, norm_mul, Complex.norm_I, one_mul, max_self,
    ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

/-- The reflected coefficient at a real endpoint is bounded by the maximum-norm
distance of the scaled state to any purely forward state. -/
theorem norm_freeCoeffB_le_of_scaled_state_close {u t δ : ℝ} {X V : ℝ → ℂ}
    {a : ℂ} (hclose : ‖(X t, V t / (u : ℂ)) - (a, Complex.I * a)‖ ≤ δ) :
    ‖freeCoeffB u X V t‖ ≤ δ := by
  have hphase : ‖Complex.exp ((u : ℂ) * Complex.I * t)‖ = 1 := by
    rw [show (u : ℂ) * Complex.I * t = ((u * t : ℝ) : ℂ) * Complex.I by
      rw [Complex.ofReal_mul, mul_right_comm]]
    exact Complex.norm_exp_ofReal_mul_I _
  have hx : ‖X t - a‖ ≤ δ := (norm_fst_le _).trans hclose
  have hv : ‖V t / (u : ℂ) - Complex.I * a‖ ≤ δ := (norm_snd_le _).trans hclose
  have hcancel : (Complex.I * a) / Complex.I = a := by
    rw [mul_comm, mul_div_cancel_right₀ _ Complex.I_ne_zero]
  have hsub : X t - V t / ((u : ℂ) * Complex.I) =
      (X t - a) - (V t / (u : ℂ) - Complex.I * a) / Complex.I := by
    rw [div_mul_eq_div_div, sub_div, hcancel]
    ring
  rw [freeCoeffB, hsub, norm_mul, hphase, mul_one, norm_div, Complex.norm_two]
  apply (div_le_iff₀ zero_lt_two).2
  calc
    _ ≤ ‖X t - a‖ + ‖(V t / (u : ℂ) - Complex.I * a) / Complex.I‖ := norm_sub_le _ _
    _ ≤ δ * 2 := by
      rw [norm_div, Complex.norm_I, div_one, mul_two]
      exact add_le_add hx hv

/-- For the unit forward datum at the left endpoint `-T`, a right state within
`δ` of its signed copy has reflected free coefficient of modulus at most `δ`. -/
theorem norm_freeCoeffB_le_of_close_to_signed_left_data
    {u T t δ : ℝ} {X V : ℝ → ℂ} (n : ℕ)
    (hclose : let a := Complex.exp (-((u * T : ℝ) : ℂ) * Complex.I)
      ‖(X t, V t / (u : ℂ)) - (-1 : ℂ) ^ n • (a, Complex.I * a)‖ ≤ δ) :
    ‖freeCoeffB u X V t‖ ≤ δ := by
  let a := Complex.exp (-((u * T : ℝ) : ℂ) * Complex.I)
  apply norm_freeCoeffB_le_of_scaled_state_close (a := (-1 : ℂ) ^ n * a)
  simpa only [Prod.smul_mk, smul_eq_mul, mul_left_comm ((-1 : ℂ) ^ n) Complex.I] using hclose

end NLW
