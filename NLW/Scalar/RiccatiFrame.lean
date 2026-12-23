module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The high-frequency Riccati frame

These are the pointwise frame identities in the proof of Lemma 8.12, in the coordinates `(Y₋, Y₊)`.
Differentiation is with respect to the real angle.
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.Elementwise

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "I" => Complex.I

private noncomputable def riccatiGap (z : ℂ) : ℝ := 1 - ‖z‖ ^ 2

private noncomputable def riccatiScale (z : ℂ) : ℝ := (Real.sqrt (riccatiGap z))⁻¹

private def riccatiColumns (z : ℂ) : Mat := !![1, conj z; z, 1]

private def riccatiColumnsDeriv (v : ℂ) : Mat := !![0, conj v; v, 0]

/-- The normalized frame whose first column spans the graph of `z`. -/
@[expose] noncomputable def riccatiFrame (z : ℂ) : Mat :=
  (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • !![1, conj z; z, 1]

/-- The explicit inverse frame, with the same real normalization. -/
@[expose] noncomputable def riccatiInverseFrame (z : ℂ) : Mat :=
  (Real.sqrt (1 - ‖z‖ ^ 2))⁻¹ • !![1, -conj z; -z, 1]

/-- The frozen angle generator in the order `(Y₋, Y₊)`. -/
@[expose] noncomputable def riccatiAngleMatrix (k d : ℝ) : Mat :=
  !![-I * ((k : ℂ) + d), -I * d; I * d, I * ((k : ℂ) + d)]

/-- The matrix of the indefinite current form in the frozen angle coordinates. -/
@[expose] def riccatiCurrent : Mat := !![1, 0; 0, -1]

/-- The graph residual evaluated at value `z` and angle derivative `v`. -/
@[expose] noncomputable def riccatiResidual (k d : ℝ) (z v : ℂ) : ℂ :=
  v - 2 * I * k * z - I * d * (1 + z) ^ 2

private theorem riccati_gap_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < riccatiGap z := by
  unfold riccatiGap
  nlinarith [norm_nonneg z]

private theorem riccati_scale_sq {z : ℂ} (hz : ‖z‖ < 1) :
    riccatiScale z * riccatiScale z = (riccatiGap z)⁻¹ := by
  rw [riccatiScale, ← mul_inv, ← pow_two, Real.sq_sqrt (riccati_gap_pos hz).le]

private theorem frame_eq (z : ℂ) : riccatiFrame z = riccatiScale z • riccatiColumns z := rfl

private theorem inverse_frame_eq (z : ℂ) :
    riccatiInverseFrame z = riccatiScale z • riccatiColumns (-z) := by
  simp only [riccatiInverseFrame, riccatiScale, riccatiGap, riccatiColumns, map_neg]

private theorem columns_mul_neg (z : ℂ) :
    riccatiColumns z * riccatiColumns (-z) = riccatiGap z • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [riccatiColumns, riccatiGap, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.real_smul, Complex.mul_conj', mul_comm, sub_eq_add_neg, add_comm]

/-- The normalized frame and its explicit inverse multiply to the identity
in either order throughout the open unit disk. -/
theorem riccati_frame_inverse_products {z : ℂ} (hz : ‖z‖ < 1) :
    riccatiFrame z * riccatiInverseFrame z = 1 ∧
      riccatiInverseFrame z * riccatiFrame z = 1 := by
  have hneg : riccatiColumns (-z) * riccatiColumns z = riccatiGap z • (1 : Mat) := by
    simpa only [neg_neg, riccatiGap, norm_neg] using columns_mul_neg (-z)
  constructor <;> rw [frame_eq, inverse_frame_eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, riccati_scale_sq hz]
  · rw [columns_mul_neg, smul_smul, inv_mul_cancel₀ (riccati_gap_pos hz).ne', one_smul]
  · rw [hneg, smul_smul, inv_mul_cancel₀ (riccati_gap_pos hz).ne', one_smul]

/-- The explicit inverse agrees with the Mathlib matrix inverse. -/
theorem riccati_inverse_frame_eq_inv {z : ℂ} (hz : ‖z‖ < 1) :
    riccatiInverseFrame z = (riccatiFrame z)⁻¹ :=
  Matrix.inv_eq_left_inv (riccati_frame_inverse_products hz).2 |>.symm

/-- The normalized frame preserves the current form. -/
theorem riccati_frame_preserves_current {z : ℂ} (hz : ‖z‖ < 1) :
    (riccatiFrame z)ᴴ * riccatiCurrent * riccatiFrame z = riccatiCurrent := by
  have h : (riccatiFrame z)ᴴ * riccatiCurrent = riccatiCurrent * riccatiInverseFrame z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [riccatiFrame, riccatiInverseFrame, riccatiCurrent, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.real_smul]
  rw [h, mul_assoc, (riccati_frame_inverse_products hz).2, mul_one]

/-- The frozen angle generator is skew for the current form. -/
theorem riccati_angle_matrix_current (k d : ℝ) :
    (riccatiAngleMatrix k d)ᴴ * riccatiCurrent + riccatiCurrent * riccatiAngleMatrix k d = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [riccatiAngleMatrix, riccatiCurrent, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Complex.conj_I]

private theorem hasDerivAt_riccati_scale {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    DifferentiableAt ℝ (fun s => riccatiScale (g s)) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hgap := HasDerivAt.sub (hasDerivAt_const t (1 : ℝ))
    (HasDerivAt.add (hre.pow 2) (him.pow 2))
  have hgapAt := HasDerivAt.congr_of_eventuallyEq hgap
    (f₁ := fun s => riccatiGap (g s)) (Filter.Eventually.of_forall fun s => by
      change 1 - ‖g s‖ ^ 2 = 1 - ((g s).re ^ 2 + (g s).im ^ 2)
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two])
  have hs := hgapAt.sqrt (riccati_gap_pos hz).ne'
  exact (hs.inv (Real.sqrt_pos.2 (riccati_gap_pos hz)).ne').differentiableAt

private theorem hasDerivAt_riccati_frame {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    HasDerivAt (fun s => riccatiFrame (g s))
      (deriv (fun s => riccatiScale (g s)) t • riccatiColumns (g t) +
        riccatiScale (g t) • riccatiColumnsDeriv v) t := by
  have ha := (hasDerivAt_riccati_scale hg hz).hasDerivAt
  have hc : HasDerivAt (fun s => conj (g s)) (conj v) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hg
  change HasDerivAt (fun s i j => riccatiFrame (g s) i j) (fun i j => _) t
  simp only [hasDerivAt_pi, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  all_goals
    simp only [frame_eq, riccatiColumns, riccatiColumnsDeriv, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.real_smul, mul_one, mul_zero, add_zero]
  · exact ha.ofReal_comp
  · exact ha.ofReal_comp.mul hc
  · exact ha.ofReal_comp.mul hg
  · exact ha.ofReal_comp

private theorem riccati_sandwich {z : ℂ} (hz : ‖z‖ < 1) (M : Mat) :
    riccatiInverseFrame z * M * riccatiFrame z =
      (riccatiGap z)⁻¹ • (riccatiColumns (-z) * M * riccatiColumns z) := by
  rw [inverse_frame_eq, frame_eq, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, riccati_scale_sq hz]

/-- The conjugate of the frozen angle matrix, with the normalization squared
giving the denominator `1 - ‖z‖²`. -/
theorem riccati_conjugation (k d : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    let a := -I * ((k : ℂ) + d)
    let b := I * (d : ℂ)
    let q := a - b * z - conj z * (b - a * z)
    let e := riccatiResidual k d z 0
    riccatiInverseFrame z * riccatiAngleMatrix k d * riccatiFrame z =
      (1 - ‖z‖ ^ 2)⁻¹ • !![q, -conj e; -e, conj q] := by
  rw [riccati_sandwich hz]
  dsimp only [riccatiGap]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [riccatiColumns, riccatiAngleMatrix, riccatiResidual, Matrix.mul_apply,
      Fin.sum_univ_two, Complex.conj_I, map_ofNat] <;> ring

/-- The angle generator in the normalized moving frame. -/
@[expose] noncomputable def riccatiTransformed (k d : ℝ) (g : ℝ → ℂ) (t : ℝ) : Mat :=
  riccatiInverseFrame (g t) * riccatiAngleMatrix k d * riccatiFrame (g t) -
    riccatiInverseFrame (g t) * deriv (fun s => riccatiFrame (g s)) t

private theorem transformed_eq {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (k d : ℝ) (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    riccatiTransformed k d g t =
      (riccatiGap (g t))⁻¹ •
        (riccatiColumns (-g t) *
          (riccatiAngleMatrix k d * riccatiColumns (g t) - riccatiColumnsDeriv v)) -
      (deriv (fun s => riccatiScale (g s)) t * Real.sqrt (riccatiGap (g t))) • (1 : Mat) := by
  have hscale : Real.sqrt (riccatiGap (g t)) ≠ 0 :=
    (Real.sqrt_pos.2 (riccati_gap_pos hz)).ne'
  have hneg : riccatiColumns (-g t) * riccatiColumns (g t) = riccatiGap (g t) • (1 : Mat) := by
    simpa only [neg_neg, riccatiGap, norm_neg] using columns_mul_neg (-g t)
  have hTRaw : riccatiInverseFrame (g t) * riccatiColumns (g t) =
      Real.sqrt (riccatiGap (g t)) • (1 : Mat) := by
    rw [inverse_frame_eq, Matrix.smul_mul, hneg, smul_smul]
    congr 1
    calc
      _ = (Real.sqrt (riccatiGap (g t)))⁻¹ * (Real.sqrt (riccatiGap (g t))) ^ 2 := by
        rw [Real.sq_sqrt (riccati_gap_pos hz).le]
        rfl
      _ = _ := by field_simp
  rw [riccatiTransformed, (hasDerivAt_riccati_frame hg hz).deriv, riccati_sandwich hz,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hTRaw, smul_smul, inverse_frame_eq,
    Matrix.smul_mul, smul_smul, riccati_scale_sq hz]
  simp only [mul_sub, smul_sub, mul_assoc]
  abel

/-- The lower and upper off-diagonal entries are respectively the negative
residual and its conjugate, divided by `1 - ‖g t‖²`. The derivative of the
real normalization contributes only a scalar multiple of the identity. -/
theorem riccati_transformed_off_diagonal {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (k d : ℝ) (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    let e := riccatiResidual k d (g t) v
    let Δ : ℂ := ((1 - ‖g t‖ ^ 2 : ℝ) : ℂ)
    riccatiTransformed k d g t 1 0 = -e / Δ ∧
      riccatiTransformed k d g t 0 1 = -conj e / Δ := by
  rw [transformed_eq k d hg hz]
  constructor <;>
    simp [riccatiGap, riccatiColumns, riccatiColumnsDeriv, riccatiAngleMatrix, riccatiResidual,
      Complex.real_smul, Complex.conj_I, map_ofNat, div_eq_mul_inv] <;>
    ring

private theorem hasDerivAt_riccati_matrix_mul {A B : ℝ → Mat} {A' B' : Mat} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => A s * B s) (A' * B t + A t * B') t := by
  have hAi (i j : Fin 2) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j
  have hBi (i j : Fin 2) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hB i) j
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  exact (HasDerivAt.add ((hAi i 0).mul (hBi 0 j))
    ((hAi i 1).mul (hBi 1 j))).congr_deriv (by ring)

private theorem hasDerivAt_riccati_conjTranspose {A : ℝ → Mat} {D : Mat} {t : ℝ}
    (hA : HasDerivAt A D t) : HasDerivAt (fun s => (A s)ᴴ) Dᴴ t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp hA j) i)

private theorem riccati_current_derivative {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    let R := riccatiFrame (g t)
    let D := deriv (fun s => riccatiFrame (g s)) t
    Dᴴ * riccatiCurrent * R + Rᴴ * riccatiCurrent * D = 0 := by
  let J := riccatiCurrent
  have hR := (hasDerivAt_riccati_frame hg hz).differentiableAt.hasDerivAt
  have h := hasDerivAt_riccati_matrix_mul
    (hasDerivAt_riccati_matrix_mul (hasDerivAt_riccati_conjTranspose hR) (hasDerivAt_const t J)) hR
  have hlocal : ∀ᶠ s in nhds t, ‖g s‖ < 1 :=
    hg.continuousAt.norm.eventually_lt continuousAt_const hz
  have hconst := (hasDerivAt_const t J).congr_of_eventuallyEq
    (hlocal.mono fun _ hs => riccati_frame_preserves_current hs)
  simpa only [mul_zero, add_zero, J] using h.unique hconst

/-- The moving-frame generator is skew for the indefinite current form.
The derivative term is controlled by differentiating current preservation. -/
theorem riccati_transformed_current {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (k d : ℝ) (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    let B := riccatiTransformed k d g t
    Bᴴ * riccatiCurrent + riccatiCurrent * B = 0 := by
  let R := riccatiFrame (g t)
  let T := riccatiInverseFrame (g t)
  let D := deriv (fun s => riccatiFrame (g s)) t
  let A := riccatiAngleMatrix k d
  let J := riccatiCurrent
  have hJ : Jᴴ = J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, riccatiCurrent, Matrix.conjTranspose_apply]
  have hJT : J * T = Rᴴ * J := by
    calc
      _ = (Rᴴ * J * R) * T := by rw [riccati_frame_preserves_current hz]
      _ = _ := by rw [mul_assoc, (riccati_frame_inverse_products hz).1, mul_one]
  have hB : J * riccatiTransformed k d g t = Rᴴ * J * (A * R - D) := by
    change J * (T * A * R - T * D) = _
    rw [mul_assoc T, ← mul_sub, ← mul_assoc, hJT]
  have hB' : (riccatiTransformed k d g t)ᴴ * J = (A * R - D)ᴴ * J * R := by
    have h := congrArg Matrix.conjTranspose hB
    simpa only [Matrix.conjTranspose_mul, hJ, Matrix.conjTranspose_conjTranspose, mul_assoc] using h
  change (riccatiTransformed k d g t)ᴴ * J + J * riccatiTransformed k d g t = 0
  rw [hB', hB, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  calc
    _ = Rᴴ * (Aᴴ * J + J * A) * R - (Dᴴ * J * R + Rᴴ * J * D) := by noncomm_ring
    _ = 0 := by
      rw [show Aᴴ * J + J * A = 0 from riccati_angle_matrix_current k d,
        show Dᴴ * J * R + Rᴴ * J * D = 0 from riccati_current_derivative hg hz,
        mul_zero, zero_mul, sub_zero]

/-- Both diagonal entries of the transformed generator are purely imaginary. -/
theorem riccati_transformed_diagonal_re {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (k d : ℝ) (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) (i : Fin 2) :
    (riccatiTransformed k d g t i i).re = 0 := by
  have h := congrArg (fun M : Mat => (M i i).re) (riccati_transformed_current k d hg hz)
  fin_cases i <;>
    simp [riccatiCurrent, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.add_re, Matrix.vecMul, dotProduct] at h ⊢ <;> linarith only [h]

/-- The diagonal frequencies are opposite, with an exact formula for the shift
from the free frequency. The scalar normalization derivative is real. -/
theorem riccati_transformed_diagonal_im {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (k d : ℝ) (hg : HasDerivAt g v t) (hz : ‖g t‖ < 1) :
    let z := g t
    let q := (-k * (1 + ‖z‖ ^ 2) - d * ‖1 + z‖ ^ 2 + (conj z * v).im) / (1 - ‖z‖ ^ 2)
    (riccatiTransformed k d g t 0 0).im = q ∧
      (riccatiTransformed k d g t 1 1).im = -q := by
  rw [transformed_eq k d hg hz]
  dsimp only
  simp only [Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul, Complex.sub_im,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  constructor <;>
    simp [riccatiGap, riccatiColumns, riccatiColumnsDeriv, riccatiAngleMatrix,
      Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.sub_im,
      Complex.add_re, Complex.sub_re, Complex.sq_norm, Complex.normSq_apply,
      div_eq_mul_inv] <;> ring

private theorem riccati_gap_inv_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (1 - ‖z‖ ^ 2)⁻¹ ≤ 4 / 3 := by
  have hΔ : (3 / 4 : ℝ) ≤ 1 - ‖z‖ ^ 2 := by
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz)]
  rw [← one_div, div_le_iff₀ (show 0 < 1 - ‖z‖ ^ 2 by linarith)]
  linarith only [hΔ]

private theorem riccati_scale_bounds {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    0 ≤ riccatiScale z ∧ riccatiScale z ≤ 2 ∧
      0 ≤ riccatiScale z - 1 ∧ riccatiScale z - 1 ≤ 2 * ‖z‖ := by
  have hz₀ := norm_nonneg z
  have hgap : 3 / 4 ≤ riccatiGap z := by
    unfold riccatiGap
    nlinarith [mul_nonneg hz₀ (sub_nonneg.mpr hz)]
  have hs := Real.sq_sqrt (show 0 ≤ riccatiGap z by linarith)
  have hs₀ := Real.sqrt_nonneg (riccatiGap z)
  have hs₁ : Real.sqrt (riccatiGap z) ≤ 1 := by
    nlinarith [sq_nonneg (‖z‖), sq_nonneg (Real.sqrt (riccatiGap z) - 1), show
      riccatiGap z = 1 - ‖z‖ ^ 2 from rfl]
  have hs₂ : 1 / 2 ≤ Real.sqrt (riccatiGap z) := by nlinarith
  have hspos : 0 < Real.sqrt (riccatiGap z) := by linarith
  have hdiff : 1 - Real.sqrt (riccatiGap z) ≤ ‖z‖ := by
    have h := mul_nonneg hs₀ (sub_nonneg.mpr hs₁)
    nlinarith [show riccatiGap z = 1 - ‖z‖ ^ 2 from rfl,
      mul_nonneg hz₀ (show 0 ≤ 1 - ‖z‖ by linarith)]
  unfold riccatiScale
  refine ⟨(inv_pos.mpr hspos).le, ?_, ?_, ?_⟩ <;> rw [← one_div]
  · exact (div_le_iff₀ hspos).mpr (by linarith)
  · exact sub_nonneg.mpr ((le_div_iff₀ hspos).mpr (by simpa only [one_mul]))
  · rw [sub_le_iff_le_add, div_le_iff₀ hspos]
    nlinarith [mul_nonneg hz₀ (show 0 ≤ 2 * Real.sqrt (riccatiGap z) - 1 by linarith)]

/-- In the entrywise maximum norm, the frame and inverse differ from the
identity by at most `2 ‖z‖` on the closed half-disk. -/
theorem riccati_frame_sub_one_norm {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖riccatiFrame z - 1‖ ≤ 2 * ‖z‖ ∧ ‖riccatiInverseFrame z - 1‖ ≤ 2 * ‖z‖ := by
  have h := riccati_scale_bounds hz
  have hoff : riccatiScale z * ‖z‖ ≤ 2 * ‖z‖ :=
    mul_le_mul_of_nonneg_right h.2.1 (norm_nonneg z)
  have hdiag : ‖(riccatiScale z : ℂ) - 1‖ ≤ 2 * ‖z‖ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg h.2.2.1]
    exact h.2.2.2
  have hframe : ∀ w : ℂ, ‖w‖ = ‖z‖ →
      ‖riccatiScale z • riccatiColumns w - 1‖ ≤ 2 * ‖z‖ := by
    intro w hw
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    fin_cases i <;> fin_cases j
    · simpa [riccatiColumns, Complex.real_smul] using hdiag
    · simpa [riccatiColumns, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg h.1, Complex.norm_conj, hw] using hoff
    · simpa [riccatiColumns, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg h.1, hw] using hoff
    · simpa [riccatiColumns, Complex.real_smul] using hdiag
  rw [frame_eq, inverse_frame_eq]
  exact ⟨hframe z rfl, hframe (-z) (norm_neg z)⟩

/-- The same half-disk bounds in the maximum-row-sum operator norm. -/
theorem riccati_frame_sub_one_opNorm {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    (open scoped Matrix.Norms.Operator in ‖riccatiFrame z - 1‖) ≤ 4 * ‖z‖ ∧
      (open scoped Matrix.Norms.Operator in ‖riccatiInverseFrame z - 1‖) ≤ 4 * ‖z‖ := by
  have h (M : Mat) (hM : ‖M‖ ≤ 2 * ‖z‖) :
      (open scoped Matrix.Norms.Operator in ‖M‖) ≤ 4 * ‖z‖ := by
    have hn := Matrix.linfty_opNorm_le_card_nsmul_norm M
    simp only [Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hn
    linarith only [hn, hM]
  exact ⟨h _ (riccati_frame_sub_one_norm hz).1, h _ (riccati_frame_sub_one_norm hz).2⟩

/-- Both off-diagonal entries of the transformed generator are bounded by
`4/3` times the residual norm on the closed half-disk. -/
theorem riccati_transformed_off_diagonal_norm {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (k d : ℝ) (hg : HasDerivAt g v t) (hz : ‖g t‖ ≤ 1 / 2) :
    let E := riccatiResidual k d (g t) v
    ‖riccatiTransformed k d g t 1 0‖ ≤ (4 / 3) * ‖E‖ ∧
      ‖riccatiTransformed k d g t 0 1‖ ≤ (4 / 3) * ‖E‖ := by
  have hlt : ‖g t‖ < 1 := by linarith
  have hΔ' : 0 < 1 - ‖g t‖ ^ 2 := riccati_gap_pos hlt
  obtain ⟨h₁, h₂⟩ := riccati_transformed_off_diagonal k d hg hlt
  dsimp only
  rw [h₁, h₂]
  simp only [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hΔ'.le]
  have hi := riccati_gap_inv_le hz
  rw [div_eq_mul_inv, mul_comm (4 / 3 : ℝ)]
  exact ⟨mul_le_mul_of_nonneg_left hi (norm_nonneg _),
    mul_le_mul_of_nonneg_left hi (norm_nonneg _)⟩

/-- On the closed half-disk, both diagonal frequencies differ from their
respective free frequencies by the same bounded amount. -/
theorem riccati_transformed_diagonal_error_bound {g : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (k d : ℝ) (hg : HasDerivAt g v t) (hz : ‖g t‖ ≤ 1 / 2) :
    let err := (4 / 3) * (2 * |k| * ‖g t‖ ^ 2 + (9 / 4) * |d| + ‖g t‖ * ‖v‖)
    |(riccatiTransformed k d g t 0 0).im + k| ≤ err ∧
      |(riccatiTransformed k d g t 1 1).im - k| ≤ err := by
  let z := g t
  have hlt : ‖z‖ < 1 := by linarith
  have hgpos : 0 < 1 - ‖z‖ ^ 2 := riccati_gap_pos hlt
  have hz1 : ‖1 + z‖ ≤ 3 / 2 :=
    (norm_add_le (1 : ℂ) z).trans (by rw [norm_one]; linarith)
  have hz1sq : ‖1 + z‖ ^ 2 ≤ 9 / 4 := by
    nlinarith [mul_nonneg (norm_nonneg (1 + z)) (sub_nonneg.mpr hz1)]
  have him := Complex.abs_im_le_norm (conj z * v)
  rw [norm_mul, Complex.norm_conj] at him
  have hn : |-2 * k * ‖z‖ ^ 2 - d * ‖1 + z‖ ^ 2 + (conj z * v).im| ≤
      2 * |k| * ‖z‖ ^ 2 + (9 / 4) * |d| + ‖z‖ * ‖v‖ := by
    calc
      _ ≤ |-2 * k * ‖z‖ ^ 2| + |-(d * ‖1 + z‖ ^ 2)| + |(conj z * v).im| := by
        rw [sub_eq_add_neg]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ _ := by
        simp only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖z‖),
          abs_of_nonneg (sq_nonneg ‖1 + z‖), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hd : |d| * ‖1 + z‖ ^ 2 ≤ (9 / 4) * |d| :=
          (mul_le_mul_of_nonneg_left hz1sq (abs_nonneg d)).trans_eq (mul_comm _ _)
        linarith only [hd, him]
  obtain ⟨h₀, h₁⟩ := riccati_transformed_diagonal_im k d hg hlt
  have he :
      (riccatiTransformed k d g t 0 0).im + k =
        (-2 * k * ‖z‖ ^ 2 - d * ‖1 + z‖ ^ 2 + (conj z * v).im) / (1 - ‖z‖ ^ 2) := by
    rw [h₀]
    change (-k * (1 + ‖z‖ ^ 2) - d * ‖1 + z‖ ^ 2 + (conj z * v).im) / (1 - ‖z‖ ^ 2) + k = _
    field_simp [hgpos.ne']
    ring
  have hneg : (riccatiTransformed k d g t 1 1).im - k =
      -((riccatiTransformed k d g t 0 0).im + k) := by
    rw [h₀, h₁]
    ring
  dsimp only
  rw [hneg, abs_neg, he, abs_div, abs_of_nonneg hgpos.le, div_eq_inv_mul]
  have hb := mul_le_mul (riccati_gap_inv_le hz) hn (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4 / 3)
  exact ⟨hb, hb⟩

end NLW
