module

public import NLW.Oscillator.SmallChange
public import NLW.Oscillator.SmallExtension
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Evolution in the inverse small-frequency frame

The angle derivative of the inverse frame cancels the principal nondiagonal
generator. The frequency derivative contributes to the transformed lower-order
coefficient, and the forcing is multiplied by the inverse frame.
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Vec" => Fin 2 → ℂ

/-- The two signed diagonal entries of the Bloch generator. -/
@[expose] noncomputable def lowFrameDiagonal (β : ℝ) : Mat :=
  Matrix.diagonal ![(β : ℂ) * Complex.I, -(β : ℂ) * Complex.I]

/-- Fréchet differentiation of matrix inversion composed with a two-parameter frame. -/
theorem hasFDerivAt_low_frame_inverse {R : ℝ × ℝ → Mat}
    {D : (ℝ × ℝ) →L[ℝ] Mat} {x : ℝ × ℝ}
    (hR : HasFDerivAt R D x) (hdet : (R x).det ≠ 0) :
    HasFDerivAt (fun p => (R p)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ Mat (R x)⁻¹ (R x)⁻¹).comp D) x := by
  let : CompleteSpace Mat := FiniteDimensional.completeSpace ℝ _
  obtain ⟨u, hu⟩ := (R x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hi : (↑u⁻¹ : Mat) = (R x)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h
  simpa only [hi, Function.comp_def, ← Matrix.nonsing_inv_eq_ringInverse] using h.comp x hR

private theorem inverse_angle_algebra {R A B : Mat} {k : ℝ}
    (hdet : R.det ≠ 0) :
    -(R⁻¹ * (k • A * R - R * B) * R⁻¹) = B * R⁻¹ - k • (R⁻¹ * A) := by
  have hu := isUnit_iff_ne_zero.mpr hdet
  rw [mul_sub, sub_mul, neg_sub, ← mul_assoc R⁻¹ R B, Matrix.nonsing_inv_mul R hu,
    one_mul, ← mul_assoc R⁻¹ (k • A) R,
    Matrix.mul_nonsing_inv_cancel_right R _ hu, Matrix.mul_smul]

/-- If the frame solves the angle equation, its inverse solves the corresponding
right-multiplication equation. -/
theorem hasDerivAt_low_frame_inverse_angle {R : ℝ → Mat} {A : Mat} {θ k β : ℝ}
    (hR : HasDerivAt R (k • A * R θ - R θ * lowFrameDiagonal β) θ)
    (hdet : (R θ).det ≠ 0) :
    HasDerivAt (fun s => (R s)⁻¹)
      (lowFrameDiagonal β * (R θ)⁻¹ - k • ((R θ)⁻¹ * A)) θ := by
  let : CompleteSpace Mat := FiniteDimensional.completeSpace ℝ _
  obtain ⟨u, hu⟩ := (R θ).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hdet)
  have hi : (↑u⁻¹ : Mat) = (R θ)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq θ hR hu
  change HasDerivAt (fun s => Ring.inverse (R s))
    (-((↑u⁻¹ : Mat) * (k • A * R θ - R θ * lowFrameDiagonal β) * (↑u⁻¹ : Mat))) θ at h
  simpa only [hi, ← Matrix.nonsing_inv_eq_ringInverse, inverse_angle_algebra hdet] using h

/-- The inverse angle equation for the complexification of the actual reduced Hill generator. -/
theorem hasDerivAt_small_hill_inverse_frame_angle {R : ℝ → Mat} {P g : ℝ → ℝ}
    {α E θ k β : ℝ}
    (hR : HasDerivAt R
      (k • (smallHillReducedGenerator P g α E k θ).map Complex.ofReal *
        R θ - R θ * lowFrameDiagonal β) θ)
    (hdet : (R θ).det ≠ 0) :
    HasDerivAt (fun s => (R s)⁻¹)
      (lowFrameDiagonal β * (R θ)⁻¹ -
        k • ((R θ)⁻¹ * (smallHillReducedGenerator P g α E k θ).map Complex.ofReal)) θ :=
  hasDerivAt_low_frame_inverse_angle hR hdet

private theorem hasDerivAt_low_frame_mulVec {A : ℝ → Mat} {Z : ℝ → Vec}
    {A' : Mat} {Z' : Vec} {t : ℝ}
    (hA : HasDerivAt A A' t) (hZ : HasDerivAt Z Z' t) :
    HasDerivAt (fun s => A s *ᵥ Z s) (A' *ᵥ Z t + A t *ᵥ Z') t := by
  have hentry (i j : Fin 2) : HasDerivAt (fun s => A s i j) (A' i j) t :=
    (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hA
  apply hasDerivAt_pi.mpr
  intro i
  have h := ((hentry i 0).mul (hasDerivAt_pi.mp hZ 0)).add
    ((hentry i 1).mul (hasDerivAt_pi.mp hZ 1))
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply]
  exact h.congr_deriv (by ring)

private theorem low_frame_transport_algebra {R A B C Tk : Mat} {z F : Vec}
    {H k freq σ : ℝ} (hH : H ≠ 0) (hk : k = H * freq) (hdet : R.det ≠ 0) :
    (H⁻¹ • (B * R⁻¹ - k • (R⁻¹ * A)) + (σ * k) • Tk) *ᵥ z +
        R⁻¹ *ᵥ ((freq • A) *ᵥ z + C *ᵥ z + F) =
      (H⁻¹ • B + R⁻¹ * C * R + (σ * k) • Tk * R) *ᵥ (R⁻¹ *ᵥ z) + R⁻¹ *ᵥ F := by
  have hscale : H⁻¹ * k = freq := by rw [hk, ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  have hu := isUnit_iff_ne_zero.mpr hdet
  have hconj :
      (H⁻¹ • B + R⁻¹ * C * R + (σ * k) • Tk * R) * R⁻¹ =
        H⁻¹ • (B * R⁻¹) + R⁻¹ * C + (σ * k) • Tk := by
    rw [add_mul, add_mul, Matrix.mul_nonsing_inv_cancel_right R _ hu,
      Matrix.mul_nonsing_inv_cancel_right R _ hu, Matrix.smul_mul]
  rw [Matrix.mulVec_mulVec, hconj]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, smul_sub,
    smul_smul, hscale, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  abel

/-- Along a varying angle and frequency, the inverse frame conjugates the forced
system. The transformed coefficient is T C R + (r₁ - δ) k (∂ₖ T) R. -/
theorem hasDerivAt_low_frame_evolution {R : ℝ × ℝ → Mat}
    {D : (ℝ × ℝ) →L[ℝ] Mat} {θ k : ℝ → ℝ} {Z : ℝ → Vec}
    {A C : Mat} {F : Vec} {t H freq r₁ δ β : ℝ}
    (hH : H ≠ 0) (hk : k t = H * freq)
    (hθ : HasDerivAt θ H⁻¹ t) (hk' : HasDerivAt k ((r₁ - δ) * k t) t)
    (hR : HasFDerivAt R D (θ t, k t)) (hdet : (R (θ t, k t)).det ≠ 0)
    (hangle : HasDerivAt (fun s => R (s, k t))
      (k t • A * R (θ t, k t) - R (θ t, k t) * lowFrameDiagonal β) (θ t))
    (hZ : HasDerivAt Z ((freq • A) *ᵥ Z t + C *ᵥ Z t + F) t) :
    let T := fun p => (R p)⁻¹
    let C' := T (θ t, k t) * C * R (θ t, k t) +
      ((r₁ - δ) * k t) • deriv (fun q => T (θ t, q)) (k t) * R (θ t, k t)
    HasDerivAt (fun s => T (θ s, k s) *ᵥ Z s)
      ((H⁻¹ • lowFrameDiagonal β + C') *ᵥ (T (θ t, k t) *ᵥ Z t) +
        T (θ t, k t) *ᵥ F) t := by
  dsimp only
  let L := (-ContinuousLinearMap.mulLeftRight ℝ Mat (R (θ t, k t))⁻¹
    (R (θ t, k t))⁻¹).comp D
  have hT : HasFDerivAt (fun p => (R p)⁻¹) L (θ t, k t) :=
    hasFDerivAt_low_frame_inverse hR hdet
  have hanglePath := (hasDerivAt_id (θ t)).prodMk (hasDerivAt_const (θ t) (k t))
  have hfreqPath := (hasDerivAt_const (k t) (θ t)).prodMk (hasDerivAt_id (k t))
  have hTangle : HasDerivAt (fun s => (R (s, k t))⁻¹) (L (1, 0)) (θ t) := by
    have h := hT.comp_hasDerivAt (θ t) hanglePath
    change HasDerivAt (fun s => (R (s, k t))⁻¹) (L (1, 0)) (θ t) at h
    exact h
  have hTθ := hTangle.unique (hasDerivAt_low_frame_inverse_angle hangle hdet)
  have hTfreq : HasDerivAt (fun s => (R (θ t, s))⁻¹) (L (0, 1)) (k t) := by
    have h := hT.comp_hasDerivAt (k t) hfreqPath
    change HasDerivAt (fun s => (R (θ t, s))⁻¹) (L (0, 1)) (k t) at h
    exact h
  have hTpath : HasDerivAt (fun s => (R (θ s, k s))⁻¹)
      (L (H⁻¹, (r₁ - δ) * k t)) t := by
    have h := hT.comp_hasDerivAt t (hθ.prodMk hk')
    change HasDerivAt (fun s => (R (θ s, k s))⁻¹) (L (H⁻¹, (r₁ - δ) * k t)) t at h
    exact h
  have hd :
      L (H⁻¹, (r₁ - δ) * k t) =
        H⁻¹ • L (1, 0) + ((r₁ - δ) * k t) • L (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [hd, hTθ, ← hTfreq.deriv] at hTpath
  refine (hasDerivAt_low_frame_mulVec hTpath hZ).congr_deriv ?_
  rw [← add_assoc]
  exact low_frame_transport_algebra hH hk hdet

private theorem low_frame_diagonal_smul (a b : ℝ) :
    a • lowFrameDiagonal b = lowFrameDiagonal (a * b) := by
  rw [lowFrameDiagonal, lowFrameDiagonal, ← Matrix.diagonal_smul]
  congr 1
  ext i
  fin_cases i <;> simp [Complex.real_smul, mul_assoc]

/-- The forced transformed equation for the reduced Hill generator and Bloch phase.
The diagonal coefficient uses the extended phase quotient and is valid at k = 0. -/
theorem hasDerivAt_small_hill_low_frame_evolution {P g : ℝ → ℝ} {α E : ℝ}
    {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {R : ℝ × ℝ → Mat}
    {D : (ℝ × ℝ) →L[ℝ] Mat} {θ k : ℝ → ℝ} {Z : ℝ → Vec}
    {C : Mat} {F : Vec} {t H freq r₁ δ : ℝ}
    (hH : H ≠ 0) (hk : k t = H * freq)
    (hθ : HasDerivAt θ H⁻¹ t) (hk' : HasDerivAt k ((r₁ - δ) * k t) t)
    (hR : HasFDerivAt R D (θ t, k t)) (hdet : (R (θ t, k t)).det ≠ 0)
    (hangle : HasDerivAt (fun s => R (s, k t))
      (k t • (smallHillReducedGenerator P g α E (k t) (θ t)).map Complex.ofReal *
        R (θ t, k t) - R (θ t, k t) * lowFrameDiagonal (smallBlochPhase M (k t))) (θ t))
    (hZ : HasDerivAt Z
      ((freq • (smallHillReducedGenerator P g α E (k t) (θ t)).map Complex.ofReal) *ᵥ Z t +
        C *ᵥ Z t + F) t) :
    let T := fun p => (R p)⁻¹
    let C' := T (θ t, k t) * C * R (θ t, k t) +
      ((r₁ - δ) * k t) • deriv (fun q => T (θ t, q)) (k t) * R (θ t, k t)
    HasDerivAt (fun s => T (θ s, k s) *ᵥ Z s)
      ((lowFrameDiagonal (freq * smallBlochPhaseDivided M (k t)) + C') *ᵥ
        (T (θ t, k t) *ᵥ Z t) + T (θ t, k t) *ᵥ F) t := by
  have h := hasDerivAt_low_frame_evolution hH hk hθ hk' hR hdet hangle hZ
  have hscale : H⁻¹ * k t = freq := by rw [hk, ← mul_assoc, inv_mul_cancel₀ hH, one_mul]
  dsimp only at h ⊢
  have hphase : H⁻¹ * smallBlochPhase M (k t) = freq * smallBlochPhaseDivided M (k t) := by
    rw [← mul_small_bloch_phase_divided M (k t), ← mul_assoc, hscale]
  rwa [low_frame_diagonal_smul, hphase] at h

end NLW
