module

public import NLW.Angular.LatticeSeries
public import NLW.Angular.QuadraticHeight
public import NLW.Angular.QuadraticField
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Tactic.Ring

/-! # Characters of the wave lattice -/

public section

open scoped ContDiff

namespace NLW

/-- The character with phase given by the angular mode minus the axial frequency times `x`. -/
@[expose] noncomputable def latticeChar (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (m : WaveLattice) : ℂ :=
  Complex.exp ((↑((m.1.1 : ℝ) * θ.1 + (m.1.2 : ℝ) * θ.2 -
    (quadValue m.2 / (d : ℝ)) * x) : ℂ) * Complex.I)

/-- Every lattice character value has norm one. -/
@[simp] theorem norm_lattice_char (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (m : WaveLattice) :
    ‖latticeChar d θ x m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- The character of the zero lattice mode is one. -/
@[simp] theorem lattice_char_zero (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) :
    latticeChar d θ x 0 = 1 := by
  simp [latticeChar, quadValue, Prod.fst_zero, Prod.snd_zero]

/-- Addition of lattice modes multiplies their character values. -/
theorem lattice_char_add (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (m n : WaveLattice) :
    latticeChar d θ x (m + n) = latticeChar d θ x m * latticeChar d θ x n := by
  have hphase :
      ((m + n).1.1 : ℝ) * θ.1 + ((m + n).1.2 : ℝ) * θ.2 -
          (quadValue (m + n).2 / (d : ℝ)) * x =
        ((m.1.1 : ℝ) * θ.1 + (m.1.2 : ℝ) * θ.2 - (quadValue m.2 / (d : ℝ)) * x) +
        ((n.1.1 : ℝ) * θ.1 + (n.1.2 : ℝ) * θ.2 - (quadValue n.2 / (d : ℝ)) * x) := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, quad_value_add, add_div]
    ring
  simp only [latticeChar, hphase, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem exp_ofReal_add_int_mul_two_pi (t : ℝ) (k : ℤ) :
    Complex.exp ((↑(t + (k : ℝ) * (2 * Real.pi)) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_mul,
    Complex.ofReal_ofNat, add_mul, mul_assoc (k : ℂ), Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The character is `2π`-periodic in the first angle. -/
theorem lattice_char_periodic_fst (d : ℕ) (θ₂ x : ℝ) (m : WaveLattice) :
    Function.Periodic (fun θ₁ : ℝ ↦ latticeChar d (θ₁, θ₂) x m) (2 * Real.pi) := by
  intro θ₁
  have hphase :
      (m.1.1 : ℝ) * (θ₁ + 2 * Real.pi) + (m.1.2 : ℝ) * θ₂ -
          (quadValue m.2 / (d : ℝ)) * x =
        ((m.1.1 : ℝ) * θ₁ + (m.1.2 : ℝ) * θ₂ - (quadValue m.2 / (d : ℝ)) * x) +
          (m.1.1 : ℝ) * (2 * Real.pi) := by ring
  simpa only [latticeChar, Prod.fst, Prod.snd, hphase] using
    exp_ofReal_add_int_mul_two_pi _ m.1.1

/-- The character is `2π`-periodic in the second angle. -/
theorem lattice_char_periodic_snd (d : ℕ) (θ₁ x : ℝ) (m : WaveLattice) :
    Function.Periodic (fun θ₂ : ℝ ↦ latticeChar d (θ₁, θ₂) x m) (2 * Real.pi) := by
  intro θ₂
  have hphase :
      (m.1.1 : ℝ) * θ₁ + (m.1.2 : ℝ) * (θ₂ + 2 * Real.pi) -
          (quadValue m.2 / (d : ℝ)) * x =
        ((m.1.1 : ℝ) * θ₁ + (m.1.2 : ℝ) * θ₂ - (quadValue m.2 / (d : ℝ)) * x) +
          (m.1.2 : ℝ) * (2 * Real.pi) := by ring
  simpa only [latticeChar, Prod.fst, Prod.snd, hphase] using
    exp_ofReal_add_int_mul_two_pi _ m.1.2

private noncomputable def latticePhase (d : ℕ) (m : WaveLattice) : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ :=
  (m.1.1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
  (m.1.2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) -
  (quadValue m.2 / (d : ℝ)) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ

/-- A fixed lattice mode is jointly smooth in the two angles and the axial coordinate. -/
theorem contDiff_lattice_char (d : ℕ) (m : WaveLattice) :
    ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × ℝ ↦ latticeChar d p.1 p.2 m) := by
  have h := (Complex.ofRealCLM.comp (latticePhase d m)).contDiff (n := ∞)
  exact (h.mul contDiff_const).cexp

/-- The Fréchet derivative applied to a direction multiplies the character by `I` times
 the phase evaluated on that direction. -/
theorem fderiv_lattice_char_apply (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (m : WaveLattice)
    (v : (ℝ × ℝ) × ℝ) :
    fderiv ℝ (fun p : (ℝ × ℝ) × ℝ ↦ latticeChar d p.1 p.2 m) (θ, x) v =
      latticeChar d θ x m * ((↑((m.1.1 : ℝ) * v.1.1 + (m.1.2 : ℝ) * v.1.2 -
        (quadValue m.2 / (d : ℝ)) * v.2) : ℂ) * Complex.I) := by
  have h := (Complex.ofRealCLM.comp (latticePhase d m)).hasFDerivAt (x := (θ, x))
  exact congrArg (fun L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℂ ↦ L v)
    (h.mul_const' Complex.I).cexp.fderiv

/-- Evaluating the convolution of two rapidly decaying families gives the product of
 their character series. -/
theorem lattice_series_lattice_conv (d : ℕ) (θ : ℝ × ℝ) (x : ℝ)
    {f g : WaveLattice → ℂ} (hf : RapidLattice f) (hg : RapidLattice g) :
    latticeSeries (latticeConv f g) (latticeChar d θ x) =
      latticeSeries f (latticeChar d θ x) * latticeSeries g (latticeChar d θ x) :=
  (lattice_series_mul hf hg (lattice_char_add d θ x) (norm_lattice_char d θ x)).symm

end NLW
