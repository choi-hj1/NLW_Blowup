module

public import NLW.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! Coordinate-plane rotations and their angle derivatives on three-dimensional Euclidean space. -/

public section

namespace NLW

private noncomputable def rotateVector (i j : Fin 3) (s : ℝ) (x : Space) : Space :=
  WithLp.toLp 2 fun k =>
    if k = i then Real.cos s * x i - Real.sin s * x j
    else if k = j then Real.sin s * x i + Real.cos s * x j
    else x k

private theorem rotateVector_apply (i j : Fin 3) (s : ℝ) (x : Space) (k : Fin 3) :
    rotateVector i j s x k =
      if k = i then Real.cos s * x i - Real.sin s * x j
      else if k = j then Real.sin s * x i + Real.cos s * x j
      else x k := rfl

private theorem rotateVector_neg_apply_rotateVector (i j : Fin 3) (h : i ≠ j)
    (s : ℝ) (x : Space) : rotateVector i j (-s) (rotateVector i j s x) = x := by
  apply PiLp.ext
  intro k
  by_cases hi : k = i
  · subst k
    simp only [rotateVector_apply, ite_true, ite_eq_right (Ne.symm h), Real.cos_neg, Real.sin_neg]
    calc
      _ = (Real.sin s ^ 2 + Real.cos s ^ 2) * x i := by ring
      _ = x i := by rw [Real.sin_sq_add_cos_sq, one_mul]
  by_cases hj : k = j
  · subst k
    simp only [rotateVector_apply, ite_true, ite_eq_right h.symm, Real.cos_neg, Real.sin_neg]
    calc
      _ = (Real.sin s ^ 2 + Real.cos s ^ 2) * x j := by ring
      _ = x j := by rw [Real.sin_sq_add_cos_sq, one_mul]
  · simp only [rotateVector_apply, ite_eq_right hi, ite_eq_right hj]

private theorem norm_rotateVector (i j : Fin 3) (h : i ≠ j) (s : ℝ) (x : Space) :
    ‖rotateVector i j s x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq]
  have hj : j ∈ (Finset.univ : Finset (Fin 3)).erase i :=
    Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ hj,
    ← Finset.add_sum_erase Finset.univ (fun k => x k ^ 2) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun k => x k ^ 2) hj]
  have hplane : rotateVector i j s x i ^ 2 + rotateVector i j s x j ^ 2 =
      x i ^ 2 + x j ^ 2 := by
    simp only [rotateVector_apply, ite_true, ite_eq_right h.symm]
    calc
      _ = (Real.sin s ^ 2 + Real.cos s ^ 2) * (x i ^ 2 + x j ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]
  have hfixed :
      (∑ k ∈ ((Finset.univ : Finset (Fin 3)).erase i).erase j, rotateVector i j s x k ^ 2) =
        ∑ k ∈ ((Finset.univ : Finset (Fin 3)).erase i).erase j, x k ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    obtain ⟨hkj, hk⟩ := Finset.mem_erase.mp hk
    have hki := (Finset.mem_erase.mp hk).1
    simp only [rotateVector_apply, ite_eq_right hki, ite_eq_right hkj]
  rw [← add_assoc, ← add_assoc, hplane, hfixed]

/-- Rotation by angle `s` in the ordered coordinate plane `(i, j)`, taking the `i)-th
basis vector toward the `j)-th and fixing all other coordinate axes. -/
noncomputable def rotPlane (i j : Fin 3) (h : i ≠ j) (s : ℝ) : Space ≃ₗᵢ[ℝ] Space where
  toLinearEquiv :=
    { toFun := rotateVector i j s
      invFun := rotateVector i j (-s)
      left_inv := rotateVector_neg_apply_rotateVector i j h s
      right_inv := by
        intro x
        simpa only [neg_neg] using rotateVector_neg_apply_rotateVector i j h (-s) x
      map_add' := by
        intro x y
        apply PiLp.ext
        intro k
        simp only [rotateVector_apply, PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro k
        simp only [rotateVector_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  norm_map' := norm_rotateVector i j h s

/-- The two rotated coordinates and the fixed coordinates of a plane rotation. -/
theorem rot_plane_apply (i j : Fin 3) (h : i ≠ j) (s : ℝ) (x : Space) (k : Fin 3) :
    rotPlane i j h s x k =
      if k = i then Real.cos s * x i - Real.sin s * x j
      else if k = j then Real.sin s * x i + Real.cos s * x j
      else x k := by
  unfold rotPlane
  exact rotateVector_apply i j s x k

/-- The zero-angle plane rotation fixes every vector. -/
@[simp] theorem rot_plane_zero_apply (i j : Fin 3) (h : i ≠ j) (x : Space) :
    rotPlane i j h 0 x = x := by
  apply PiLp.ext
  intro k
  rw [rot_plane_apply]
  split_ifs with hi hj
  · simp only [hi, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero]
  · simp only [hj, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, zero_add]
  · rfl

/-- The angle derivative of a rotated vector is obtained by applying the infinitesimal
coordinate-plane rotation to that vector. -/
theorem hasDerivAt_rot_plane (i j : Fin 3) (h : i ≠ j) (s : ℝ) (ω : Space) :
    HasDerivAt (fun t => rotPlane i j h t ω)
      ((rotPlane i j h s ω i) • EuclideanSpace.basisFun (Fin 3) ℝ j -
        (rotPlane i j h s ω j) • EuclideanSpace.basisFun (Fin 3) ℝ i) s := by
  let toSpace := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm
  suffices hpi : HasDerivAt (fun t k => rotPlane i j h t ω k)
      (fun k => ((rotPlane i j h s ω i) • EuclideanSpace.basisFun (Fin 3) ℝ j -
        (rotPlane i j h s ω j) • EuclideanSpace.basisFun (Fin 3) ℝ i : Space) k) s by
    exact toSpace.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hpi
  rw [hasDerivAt_pi]
  intro k
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, rot_plane_apply]
  by_cases hi : k = i
  · subst k
    simp only [ite_true, ite_eq_right h, ite_eq_right h.symm, mul_zero, mul_one, zero_sub]
    simpa only [neg_mul, neg_add_rev, sub_eq_add_neg, add_comm] using
      ((Real.hasDerivAt_cos s).mul_const (ω i)).fun_sub ((Real.hasDerivAt_sin s).mul_const (ω j))
  by_cases hj : k = j
  · subst k
    simp only [ite_true, ite_eq_right h.symm, mul_zero, mul_one, sub_zero]
    simpa only [neg_mul, sub_eq_add_neg] using
      ((Real.hasDerivAt_sin s).mul_const (ω i)).fun_add ((Real.hasDerivAt_cos s).mul_const (ω j))
  · simp only [ite_eq_right hi, ite_eq_right hj, mul_zero, sub_zero]
    exact hasDerivAt_const s (ω k)

/-- Plane rotation is jointly continuous in the angle and the vector being rotated. -/
theorem continuous_rot_plane (i j : Fin 3) (h : i ≠ j) :
    Continuous (fun z : ℝ × Space => rotPlane i j h z.1 z.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro k
  change Continuous (fun z : ℝ × Space => rotPlane i j h z.1 z.2 k)
  simp only [rot_plane_apply]
  split_ifs <;> fun_prop

end NLW
