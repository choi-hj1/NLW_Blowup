module

public import NLW.Acoustic.SeedTaperRotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The Gram matrix of the rotation fields in a chart

The half sum of the products of the components of the rotation fields in the projection chart is the
inverse metric `δ_ij - y_i y_j / J²` of the sphere of radius `J` (Section 3.3).
-/

public section

noncomputable section

open Set

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The identity `½ Σ (v_i b_j - v_j b_i)(v_i c_j - v_j c_i) = |v|² b·c - (v·b)(v·c)`. -/
private theorem half_sum_cross (v b c : Fin 3 → ℝ) :
    1 / 2 * ∑ a : Fin 3 × Fin 3, (v a.1 * b a.2 - v a.2 * b a.1) * (v a.1 * c a.2 - v a.2 * c a.1) =
      (∑ i, v i ^ 2) * (∑ i, b i * c i) - (∑ i, v i * b i) * ∑ i, v i * c i := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

private def axis (k : K) (m : Fin 3) : Space :=
  (sphereFrame (A.center k)).symm (EuclideanSpace.basisFun (Fin 3) ℝ m)

private theorem frame_apply (k : K) (m : Fin 3) (x : Space) :
    sphereFrame (A.center k) x m = ∑ l, x l * A.axis k m l := by
  have h1 : inner ℝ (A.axis k m) x = sphereFrame (A.center k) x m := by
    rw [axis, ← (sphereFrame (A.center k)).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← h1, PiLp.inner_apply]
  rfl

private theorem axis_inner (k : K) (m n : Fin 3) :
    ∑ l, A.axis k m l * A.axis k n l = if m = n then 1 else 0 := by
  rw [← A.frame_apply k n, axis, LinearIsometryEquiv.apply_symm_apply,
    EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp only [eq_comm]

private theorem frame_eq (a : Fin 3 × Fin 3) (k : K) (q : Lift) :
    A.frame a k q =
      ((A.point k q.1.2 : Space) a.1 * A.axis k 0 a.2 - (A.point k q.1.2 : Space) a.2 *
        A.axis k 0 a.1, (A.point k q.1.2 : Space) a.1 * A.axis k 1 a.2 -
          (A.point k q.1.2 : Space) a.2 * A.axis k 1 a.1) := by
  have h (m : Fin 3) : sphereFrame (A.center k)
      ((A.point k q.1.2 : Space) a.1 • EuclideanSpace.basisFun (Fin 3) ℝ a.2 -
        (A.point k q.1.2 : Space) a.2 • EuclideanSpace.basisFun (Fin 3) ℝ a.1) m =
      (A.point k q.1.2 : Space) a.1 * A.axis k m a.2 -
        (A.point k q.1.2 : Space) a.2 * A.axis k m a.1 := by
    have h1 (l : Fin 3) : sphereFrame (A.center k) (EuclideanSpace.basisFun (Fin 3) ℝ l) m =
        A.axis k m l := by
      rw [A.frame_apply, Finset.sum_eq_single l]
      · simp
      · intro j _ hj
        simp [hj]
      · exact fun hl ↦ (hl (Finset.mem_univ l)).elim
    rw [map_sub, map_smul, map_smul, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, h1, h1]
    rfl
  exact Prod.ext (h 0) (h 1)

/-- The inverse metric of the sphere of radius `J` in the projection chart. -/
theorem half_sum_frame_mul {k : K} {q : Lift} (hq : q.1.2 ∈ A.disk k) :
    let J := A.radius (A.base k)
    1 / 2 * ∑ a, (A.frame a k q).1 * (A.frame a k q).1 = 1 - q.1.2.1 ^ 2 / J ^ 2 ∧
      1 / 2 * ∑ a, (A.frame a k q).1 * (A.frame a k q).2 = -(q.1.2.1 * q.1.2.2 / J ^ 2) ∧
      1 / 2 * ∑ a, (A.frame a k q).2 * (A.frame a k q).2 = 1 - q.1.2.2 ^ 2 / J ^ 2 := by
  intro J
  have hJ : J ≠ 0 := (A.radius_pos (A.base k)).ne'
  let v : Space := A.point k q.1.2
  have hv : ∑ i, v i ^ 2 = 1 := by
    have h1 := EuclideanSpace.real_norm_sq_eq v
    rw [mem_sphere_zero_iff_norm.mp (A.point k q.1.2).property, one_pow] at h1
    exact h1.symm
  have hp : frameProjection (A.center k) (J • v) = q.1.2 := by
    have h1 : J • v = frameChart (A.center k) J q.1.2 := by
      change J • (A.point k q.1.2 : Space) = _
      rw [A.coe_point hq, smul_smul, mul_inv_cancel₀ hJ, one_smul]
    rw [h1, frameProjection_frameChart]
  have hy (m : Fin 3) : sphereFrame (A.center k) (J • v) m = J * ∑ l, v l * A.axis k m l := by
    rw [map_smul, PiLp.smul_apply, A.frame_apply]
    rfl
  have hy0 : ∑ l, v l * A.axis k 0 l = q.1.2.1 / J := by
    rw [eq_div_iff hJ, mul_comm, ← hy 0]
    exact congrArg Prod.fst hp
  have hy1 : ∑ l, v l * A.axis k 1 l = q.1.2.2 / J := by
    rw [eq_div_iff hJ, mul_comm, ← hy 1]
    exact congrArg Prod.snd hp
  have h00 := A.axis_inner k 0 0
  have h01 := A.axis_inner k 0 1
  have h11 := A.axis_inner k 1 1
  rw [ite_eq_left rfl] at h00 h11
  rw [ite_eq_right (by decide)] at h01
  simp only [A.frame_eq]
  refine ⟨?_, ?_, ?_⟩
  · refine (half_sum_cross v (A.axis k 0) (A.axis k 0)).trans ?_
    rw [hv, h00, hy0]
    ring
  · refine (half_sum_cross v (A.axis k 0) (A.axis k 1)).trans ?_
    rw [hv, h01, hy0, hy1]
    ring
  · refine (half_sum_cross v (A.axis k 1) (A.axis k 1)).trans ?_
    rw [hv, h11, hy1]
    ring

end SeedTaperAtlas

end NLW
