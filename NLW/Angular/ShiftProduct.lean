module

public import NLW.Angular.ShiftDifferential
public import NLW.Angular.Shift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# Plane-wave products in the angular shift calculation

The temporal derivative is ordinary differentiation along the lifted flow. The three spatial
derivatives use the momentum convention. The exact amplitude error in Section 5.3 is grouped by
degree in the phase frequencies.
-/

public section

open scoped ContDiff

namespace NLW

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The smooth plane wave with real linear phase `φ`. -/
@[expose] noncomputable def shiftPlaneWave (φ : X →L[ℝ] ℝ) : shiftSmoothFunctions X :=
  ⟨fun y ↦ Complex.exp ((φ y : ℂ) * Complex.I),
    ContDiff.cexp (((Complex.ofRealCLM.comp φ).contDiff (n := ∞)).mul
      (contDiff_const (c := Complex.I)))⟩

/-- Evaluating the plane wave gives the complex exponential of its phase times `I`. -/
theorem shift_plane_wave_apply (φ : X →L[ℝ] ℝ) (y : X) :
    (shiftPlaneWave φ).val y = Complex.exp ((φ y : ℂ) * Complex.I) := rfl

/-- The exponential factor itself has unit norm at every point. -/
theorem norm_shift_plane_wave (φ : X →L[ℝ] ℝ) (y : X) :
    ‖(shiftPlaneWave φ).val y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- Multiplying waves adds their phases, hence shifts every spatial frequency. -/
theorem shift_plane_wave_add (φ ψ : X →L[ℝ] ℝ) :
    shiftPlaneWave (φ + ψ) = shiftPlaneWave φ * shiftPlaneWave ψ := by
  apply Subtype.ext
  funext y
  change Complex.exp (((φ y + ψ y : ℝ) : ℂ) * Complex.I) =
    Complex.exp ((φ y : ℂ) * Complex.I) * Complex.exp ((ψ y : ℂ) * Complex.I)
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Ordinary differentiation contributes the phase frequency times `I`. -/
theorem shift_directional_derivation_plane_wave (φ : X →L[ℝ] ℝ) (v : X) :
    shiftDirectionalDerivation v (shiftPlaneWave φ) =
      ((φ v : ℂ) * Complex.I) • shiftPlaneWave φ := by
  apply Subtype.ext
  funext y
  rw [shift_directional_derivation_apply]
  change fderiv ℝ (fun w ↦ Complex.exp ((φ w : ℂ) * Complex.I)) y v =
    ((φ v : ℂ) * Complex.I) * Complex.exp ((φ y : ℂ) * Complex.I)
  rw [mul_comm ((φ v : ℂ) * Complex.I)]
  have h := (Complex.ofRealCLM.comp φ).hasFDerivAt (x := y)
  exact congrArg (fun L : X →L[ℝ] ℂ ↦ L v) (h.mul_const' Complex.I).cexp.fderiv

/-- Spatial momentum differentiation contributes the real phase frequency. -/
theorem shift_momentum_derivation_plane_wave (φ : X →L[ℝ] ℝ) (v : X) :
    shiftMomentumDerivation v (shiftPlaneWave φ) = (φ v : ℂ) • shiftPlaneWave φ := by
  apply Subtype.ext
  funext y
  rw [shift_momentum_derivation_apply, ← shift_directional_derivation_apply,
    shift_directional_derivation_plane_wave]
  change -Complex.I * (((φ v : ℂ) * Complex.I) * (shiftPlaneWave φ).val y) =
    (φ v : ℂ) * (shiftPlaneWave φ).val y
  calc
    _ = -(Complex.I * Complex.I) * ((φ v : ℂ) * (shiftPlaneWave φ).val y) := by ring
    _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]

local notation "D₀" => shiftDirectionalDerivation
local notation "D" => shiftMomentumDerivation
local notation "K₂" => shiftTransverseLaplacian
local notation "T" => shiftDifferential

/-- The pure plane-wave shift is multiplication by the wave after an explicit constant-coefficient
differential polynomial of order two in the input. The radial phase frequency is signed and equals
`-l λᵢ` in Section 5.3. -/
theorem shift_differential_plane_wave (φ : X →L[ℝ] ℝ) (t x z₁ z₂ : X)
    (u : shiftSmoothFunctions X) :
    T (D₀ t) (D x) (D z₁) (D z₂) (shiftPlaneWave φ) u =
      shiftPlaneWave φ *
        (-(((φ t : ℂ) * Complex.I) • D x (D x u)) -
          (((φ x : ℂ) * (φ t : ℂ) * Complex.I) • D x u) +
          (Complex.I / 4 : ℂ) •
            ((φ x : ℂ) • K₂ (D z₁) (D z₂) u -
              2 * ((φ z₁ : ℂ) • D z₁ (D x u) + (φ z₂ : ℂ) • D z₂ (D x u)) -
              (((φ z₁ : ℂ) ^ 2 + (φ z₂ : ℂ) ^ 2) • D x u))) := by
  simp only [shiftDifferential, shiftTransverseLaplacian,
    shift_directional_derivation_plane_wave, shift_momentum_derivation_plane_wave,
    Derivation.map_smul]
  simp only [Algebra.smul_def, map_mul, map_add, map_pow]
  ring

/-- The shifted wave carries the symbol on the left of (5.33) before using the dispersion relation.
The phase of the input enters only through its spatial frequencies. -/
theorem shift_differential_plane_wave_symbol (φ ψ : X →L[ℝ] ℝ) (t x z₁ z₂ : X) :
    T (D₀ t) (D x) (D z₁) (D z₂) (shiftPlaneWave φ) (shiftPlaneWave ψ) =
      (-Complex.I * (waveShiftSymbol 1 (φ t) (ψ x) (ψ x + φ x)
        (ψ z₁) (ψ z₂) (ψ z₁ + φ z₁) (ψ z₂ + φ z₂) : ℂ)) • shiftPlaneWave (φ + ψ) := by
  rw [shift_differential_plane_wave, shift_plane_wave_add]
  simp only [shiftTransverseLaplacian, shift_momentum_derivation_plane_wave, Derivation.map_smul]
  apply Subtype.ext
  funext y
  let ev : shiftSmoothFunctions X →ₐ[ℂ] ℂ :=
    (Pi.evalAlgHom ℂ (fun _ : X ↦ ℂ) y).comp (shiftSmoothFunctions X).val
  simp only [← show ∀ f : shiftSmoothFunctions X, ev f = f.val y from fun _ ↦ rfl]
  simp only [map_mul, map_add, map_sub, map_neg, map_ofNat, map_smul, smul_eq_mul,
    waveShiftSymbol, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- With the phase frequencies of `e_{i,l}` in (5.5) and the dispersion relation, the actual
commutator on an input plane wave gives the reduced symbol (5.33). -/
theorem shift_commutator_plane_wave_symbol_of_dispersion
    (φ ψ : X →L[ℝ] ℝ) (t x z₁ z₂ : X) (l n s k₁ k₂ : ℝ)
    (ht : φ t = l * n) (hx : φ x = -(l * s))
    (hz₁ : φ z₁ = l * k₁) (hz₂ : φ z₂ = l * k₂)
    (hs : s ≠ 0) (hdisp : 4 * n * s = k₁ ^ 2 + k₂ ^ 2) :
    shiftDifferentialCommutator (D₀ t) (D x) (D z₁) (D z₂)
        (LinearMap.mul ℂ (shiftSmoothFunctions X) (shiftPlaneWave φ)) (shiftPlaneWave ψ) =
      (-Complex.I * ((l * s / 4 * shiftTransverseSq s k₁ k₂ (ψ x) (ψ z₁) (ψ z₂) : ℝ) : ℂ)) •
        shiftPlaneWave (φ + ψ) := by
  rw [shift_differential_commutator_smooth_mul, shift_differential_plane_wave_symbol,
    ht, hx, hz₁, hz₂, ← sub_eq_add_neg]
  have h := wave_shift_symbol_eq (l := l) (n := n) (ξ := ψ x) (q₁ := ψ z₁) (q₂ := ψ z₂)
    hs rfl rfl rfl hdisp
  unfold waveShiftSymbol at h ⊢
  rw [one_mul, h]

private theorem derivation_apply_mul {R : Type*} [CommRing R] [Algebra ℂ R]
    (δ : Derivation ℂ R R) (a b : R) : δ (a * b) = δ a * b + a * δ b := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

/-- The product error of the expanded differential operator is determined by
Leibniz' rule for the mixed time-radial derivative and the transverse square. -/
theorem shift_differential_mul_sub {R : Type*} [CommRing R] [Algebra ℂ R]
    (δ₀ δx δ₁ δ₂ : Derivation ℂ R R) (a p u : R) :
    T δ₀ δx δ₁ δ₂ (a * p) u - a * T δ₀ δx δ₁ δ₂ p u =
      p * T δ₀ δx δ₁ δ₂ a u -
        (δ₀ p * δx a + δx p * δ₀ a) * δx u -
        (Complex.I / 2 : ℂ) • ((δ₁ a * δ₁ p + δ₂ a * δ₂ p) * δx u) := by
  simp only [shiftDifferential, derivation_apply_mul, map_add, shift_transverse_laplacian_mul]
  simp only [Algebra.smul_def]
  have h : (algebraMap ℂ R) (Complex.I / 2) = 2 * (algebraMap ℂ R) (Complex.I / 4) := by
    rw [← map_ofNat (algebraMap ℂ R) 2, ← map_mul]
    congr 1
    ring
  rw [h]
  ring

/-- The full amplitude error is the sum of terms of degree zero and one in the
phase frequencies. Each term differentiates the amplitude, and input derivatives
are spatial and have order at most two. -/
theorem shift_differential_plane_wave_mul_sub (φ : X →L[ℝ] ℝ) (t x z₁ z₂ : X)
    (a u : shiftSmoothFunctions X) :
    T (D₀ t) (D x) (D z₁) (D z₂) (a * shiftPlaneWave φ) u -
        a * T (D₀ t) (D x) (D z₁) (D z₂) (shiftPlaneWave φ) u =
      shiftPlaneWave φ *
        ((-(D₀ t a) * D x (D x u) - D x (D₀ t a) * D x u +
          (Complex.I / 4 : ℂ) •
            (D x a * K₂ (D z₁) (D z₂) u -
              2 * (D z₁ a * D z₁ (D x u) + D z₂ a * D z₂ (D x u)) -
              K₂ (D z₁) (D z₂) a * D x u)) +
          (-(((φ t : ℂ) * Complex.I) • D x a) * D x u -
            ((φ x : ℂ) • D₀ t a) * D x u -
            (Complex.I / 2 : ℂ) •
              (((φ z₁ : ℂ) • D z₁ a + (φ z₂ : ℂ) • D z₂ a) * D x u))) := by
  rw [shift_differential_mul_sub]
  simp only [shiftDifferential, shift_directional_derivation_plane_wave,
    shift_momentum_derivation_plane_wave]
  simp only [Algebra.smul_def]
  ring

/-- In Section 5.3 the amplitude is stationary along the lifted flow. Each surviving term then has a
spatial derivative of the amplitude. The terms linear in the temporal and transverse phase
frequencies retain just one derivative of the input. -/
theorem shift_differential_plane_wave_mul_sub_of_stationary
    (φ : X →L[ℝ] ℝ) (t x z₁ z₂ : X) (a u : shiftSmoothFunctions X) (ha : D₀ t a = 0) :
    T (D₀ t) (D x) (D z₁) (D z₂) (a * shiftPlaneWave φ) u -
        a * T (D₀ t) (D x) (D z₁) (D z₂) (shiftPlaneWave φ) u =
      shiftPlaneWave φ *
        ((Complex.I / 4 : ℂ) •
          (D x a * K₂ (D z₁) (D z₂) u -
            2 * (D z₁ a * D z₁ (D x u) + D z₂ a * D z₂ (D x u)) -
            K₂ (D z₁) (D z₂) a * D x u) +
          (-(((φ t : ℂ) * Complex.I) • D x a) * D x u -
            (Complex.I / 2 : ℂ) •
              (((φ z₁ : ℂ) • D z₁ a + (φ z₂ : ℂ) • D z₂ a) * D x u))) := by
  rw [shift_differential_plane_wave_mul_sub]
  simp only [ha, map_zero, neg_zero, zero_mul, sub_zero, zero_add, smul_zero]

end NLW
