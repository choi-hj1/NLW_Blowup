module

public import NLW.Statement
import Mathlib.Tactic.Ring

/-! Trace identities for infinitesimal rotations in real Euclidean space. -/

public section

namespace NLW

open scoped BigOperators

/-- Summing the bilinear form on the infinitesimal rotation vectors gives twice the
norm-weighted coordinate trace minus twice the radial evaluation. The sum is over all
ordered pairs, including the diagonal, and the bilinear form may be nonsymmetric. -/
theorem sum_angular_bilinear {ι : Type*} [Fintype ι] (ω : EuclideanSpace ℝ ι)
    (B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    let e := EuclideanSpace.basisFun ι ℝ
    ∑ i, ∑ j, B (ω i • e j - ω j • e i) (ω i • e j - ω j • e i) =
      2 * (‖ω‖ ^ 2 * (∑ i, B (e i) (e i)) - B ω ω) := by
  let e := EuclideanSpace.basisFun ι ℝ
  change ∑ i, ∑ j, B (ω i • e j - ω j • e i) (ω i • e j - ω j • e i) = _
  let u : ι → EuclideanSpace ℝ ι := fun i => ω i • e i
  let diagonal : ι → ι → ℝ := fun i j => ω i ^ 2 * B (e j) (e j)
  let cross : ι → ι → ℝ := fun i j => B (u i) (u j)
  have hexpand : ∑ i, u i = ω := e.sum_repr ω
  have hdiagonal : ∑ i, ∑ j, diagonal i j = ‖ω‖ ^ 2 * (∑ j, B (e j) (e j)) := by
    simp_rw [diagonal, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
  have hcross : ∑ i, ∑ j, cross i j = B ω ω := by
    calc
      ∑ i, ∑ j, cross i j = B (∑ i, u i) (∑ j, u j) := by
        have hmap : B (∑ i, u i) = ∑ i, B (u i) := map_sum B _ _
        rw [hmap, sum_apply]
        simp only [cross, map_sum]
      _ = B ω ω := by rw [hexpand]
  have hswap : ∑ i, ∑ j, (diagonal j i - cross j i) =
      ∑ i, ∑ j, (diagonal i j - cross i j) := Finset.sum_comm
  calc
    _ = ∑ i, ∑ j, ((diagonal i j - cross i j) + (diagonal j i - cross j i)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [diagonal, cross, u, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      ring
    _ = 2 * (∑ i, ∑ j, (diagonal i j - cross i j)) := by
      simp only [Finset.sum_add_distrib]
      rw [hswap, two_mul]
    _ = _ := by
      simp only [Finset.sum_sub_distrib]
      rw [hdiagonal, hcross]

/-- On the unit sphere in three dimensions, the ordered angular sum gives twice the
coordinate trace with the radial evaluation subtracted. -/
theorem sum_angular_bilinear_of_norm_eq_one (ω : Space) (hω : ‖ω‖ = 1)
    (B : Space →L[ℝ] Space →L[ℝ] ℝ) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    ∑ i, ∑ j, B (ω i • e j - ω j • e i) (ω i • e j - ω j • e i) =
      2 * ((∑ i, B (e i) (e i)) - B ω ω) := by
  simpa only [hω, one_pow, one_mul] using sum_angular_bilinear ω B

/-- The ordered off-diagonal sum of the negatives of the second infinitesimal
rotation vectors in three dimensions is four times the original vector. -/
theorem sum_angular_second_vectors (ω : Space) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    ∑ i, ∑ j ∈ Finset.univ.erase i, (ω i • e i + ω j • e j) = (4 : ℕ) • ω := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let u : Fin 3 → Space := fun i => ω i • e i
  change ∑ i, ∑ j ∈ Finset.univ.erase i, (u i + u j) = _
  have hexpand : ∑ i, u i = ω := e.sum_repr ω
  have hcard (i : Fin 3) : (Finset.univ.erase i).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have herase (i : Fin 3) : ∑ j ∈ Finset.univ.erase i, u j = ω - u i := by
    apply eq_sub_of_add_eq
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), hexpand]
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, hcard, herase]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hexpand, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  have hthree : (3 : ℕ) • ω - ω = (2 : ℕ) • ω := by
    change ((2 : ℕ) + 1) • ω - ω = _
    rw [add_nsmul, one_nsmul, add_sub_cancel_right]
  rw [hthree, ← add_nsmul]

end NLW

end
