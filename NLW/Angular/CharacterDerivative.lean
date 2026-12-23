module

public import NLW.Angular.LatticeCharacter

import NLW.Angular.LatticeOperators
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Directional derivatives of wave lattice series -/

public section

namespace NLW

/-- The complex multiplier obtained by differentiating the character in direction `(u, v)`. -/
@[expose] noncomputable def latticeCharDerivativeMultiplier (d : ℕ) (u : ℝ × ℝ) (v : ℝ)
    (m : WaveLattice) : ℂ :=
  Complex.I * (↑((m.1.1 : ℝ) * u.1 + (m.1.2 : ℝ) * u.2 -
    (quadValue m.2 / (d : ℝ)) * v) : ℂ)

/-- The directional multiplier grows at most linearly in the lattice weight. -/
theorem norm_lattice_char_derivative_multiplier_le (d : ℕ) (u : ℝ × ℝ) (v : ℝ)
    (m : WaveLattice) :
    ‖latticeCharDerivativeMultiplier d u v m‖ ≤
      (|u.1| + |u.2| + |v / (d : ℝ)|) * latticeWeight m := by
  have h₁ : |(m.1.1 : ℝ)| ≤ latticeWeight m := by
    unfold latticeWeight quadHeight
    linarith only [abs_nonneg (m.1.2 : ℝ), abs_nonneg (m.2.1 : ℝ), abs_nonneg (m.2.2 : ℝ)]
  have h₂ : |(m.1.2 : ℝ)| ≤ latticeWeight m := by
    unfold latticeWeight quadHeight
    linarith only [abs_nonneg (m.1.1 : ℝ), abs_nonneg (m.1.2 : ℝ),
      abs_nonneg (m.2.1 : ℝ), abs_nonneg (m.2.2 : ℝ)]
  have h₃ : |quadValue m.2| ≤ latticeWeight m := by
    have hsqrt : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    unfold quadValue
    calc
      _ ≤ |(m.2.1 : ℝ)| + |Real.sqrt 2 * (m.2.2 : ℝ)| := abs_add_le _ _
      _ ≤ |(m.2.1 : ℝ)| + 2 * |(m.2.2 : ℝ)| := by
        rw [_root_.abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact add_le_add_right (mul_le_mul_of_nonneg_right hsqrt (abs_nonneg _)) _
      _ ≤ latticeWeight m := by
        unfold latticeWeight quadHeight
        linarith only [abs_nonneg (m.1.1 : ℝ), abs_nonneg (m.1.2 : ℝ)]
  have haxial : (quadValue m.2 / (d : ℝ)) * v = quadValue m.2 * (v / (d : ℝ)) := by
    simp only [div_eq_mul_inv]
    ring
  simp only [latticeCharDerivativeMultiplier, Complex.norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, haxial]
  calc
    _ ≤ |(m.1.1 : ℝ) * u.1| + |(m.1.2 : ℝ) * u.2| +
        |quadValue m.2 * (v / (d : ℝ))| :=
      by
        rw [sub_eq_add_neg, ← abs_neg (quadValue m.2 * (v / (d : ℝ)))]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ latticeWeight m * |u.1| + latticeWeight m * |u.2| +
        latticeWeight m * |v / (d : ℝ)| := by
      simp only [_root_.abs_mul]
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
          (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)))
        (mul_le_mul_of_nonneg_right h₃ (abs_nonneg _))
    _ = _ := by ring

/-- Multiplying the coefficients by the directional character multiplier preserves rapid decay. -/
theorem RapidLattice.mul_char_derivative_multiplier {f : WaveLattice → ℂ}
    (hf : RapidLattice f) (d : ℕ) (u : ℝ × ℝ) (v : ℝ) :
    RapidLattice (fun m ↦ latticeCharDerivativeMultiplier d u v m * f m) :=
  hf.mul_multiplier (k := 1) (fun m ↦ by
    simpa only [pow_one] using norm_lattice_char_derivative_multiplier_le d u v m)

/-- A single character along an affine line has derivative given by its directional multiplier. -/
theorem hasDerivAt_lattice_char (d : ℕ) (θ u : ℝ × ℝ) (x v t : ℝ) (m : WaveLattice) :
    HasDerivAt (fun s : ℝ ↦ latticeChar d (θ + s • u) (x + s * v) m)
      (latticeCharDerivativeMultiplier d u v m * latticeChar d (θ + t • u) (x + t * v) m) t := by
  have hθ : HasDerivAt (fun s : ℝ ↦ θ + s • u) u t := by
    simpa only [one_smul] using ((hasDerivAt_id' (x := t)).smul_const u).const_add θ
  have hx : HasDerivAt (fun s : ℝ ↦ x + s * v) v t :=
    (hasDerivAt_mul_const (x := t) v).const_add x
  have hchar := ((contDiff_lattice_char d m).differentiable (by simp)
    (θ + t • u, x + t * v)).hasFDerivAt
  have h := hchar.comp_hasDerivAt t (hθ.prodMk hx)
  rw [fderiv_lattice_char_apply] at h
  simpa only [Function.comp_def, latticeCharDerivativeMultiplier, mul_comm, mul_left_comm] using h

/-- A rapidly decaying character series can be differentiated term by term along an affine line. -/
theorem hasDerivAt_lattice_series_along (d : ℕ) (θ u : ℝ × ℝ) (x v t : ℝ)
    {f : WaveLattice → ℂ} (hf : RapidLattice f) :
    HasDerivAt (fun s : ℝ ↦ latticeSeries f (latticeChar d (θ + s • u) (x + s * v)))
      (latticeSeries (fun m ↦ latticeCharDerivativeMultiplier d u v m * f m)
        (latticeChar d (θ + t • u) (x + t * v))) t := by
  have hterm (m : WaveLattice) (s : ℝ) :
      HasDerivAt (fun r : ℝ ↦ f m * latticeChar d (θ + r • u) (x + r * v) m)
        ((latticeCharDerivativeMultiplier d u v m * f m) *
          latticeChar d (θ + s • u) (x + s * v) m) s := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using
      (hasDerivAt_lattice_char d θ u x v s m).const_mul (f m)
  have hsum := (hf.mul_char_derivative_multiplier d u v).summable_norm
  exact hasDerivAt_tsum hsum hterm
    (fun m s ↦ by rw [Complex.norm_mul, norm_lattice_char, mul_one])
    (summable_lattice_series hf (norm_lattice_char d (θ + t • u) (x + t * v))) t

/-- The directional derivative at the base point is the series of the multiplied coefficients. -/
theorem hasDerivAt_lattice_series (d : ℕ) (θ u : ℝ × ℝ) (x v : ℝ)
    {f : WaveLattice → ℂ} (hf : RapidLattice f) :
    HasDerivAt (fun t : ℝ ↦ latticeSeries f (latticeChar d (θ + t • u) (x + t * v)))
      (latticeSeries (fun m ↦ latticeCharDerivativeMultiplier d u v m * f m)
        (latticeChar d θ x)) 0 := by
  simpa only [zero_smul, zero_mul, add_zero] using
    hasDerivAt_lattice_series_along d θ u x v 0 hf

end NLW
