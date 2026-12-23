module

public import NLW.Angular.QuadraticField
public import NLW.Angular.Weights
import NLW.Angular.QuadraticSymbol
import NLW.Angular.QuadraticLower
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.NormNum

/-!
# Integer coordinates for the angular frequency generators

The radial frequencies have a common positive denominator in the basis
`1, √2`. Integer linear combinations use this same radial denominator and
the angular denominator `10 * N` for their temporal and planar frequencies.
-/

public section

open scoped BigOperators

namespace NLW

private noncomputable def quadValueAddHom : (ℤ × ℤ) →+ ℝ where
  toFun := quadValue
  map_zero' := by
    change (↑(0 : ℤ) : ℝ) + Real.sqrt 2 * (↑(0 : ℤ) : ℝ) = 0
    simp only [Int.cast_zero, mul_zero, add_zero]
  map_add' := quad_value_add

/-- Real evaluation in the basis `1, √2` distinguishes integer pairs. -/
theorem quad_value_injective : Function.Injective quadValue := by
  intro z w h
  apply sub_eq_zero.mp
  have hv : quadValue (z - w) = 0 := by
    rw [sub_eq_add_neg, quad_value_add, quad_value_neg, h, add_neg_cancel]
  by_contra hne
  have hcoeff : (z - w).1 ≠ 0 ∨ (z - w).2 ≠ 0 := by
    by_contra! hzero
    exact hne (Prod.ext hzero.1 hzero.2)
  have hnorm := int_sq_sub_two_mul_sq_ne_zero (z - w).1 (z - w).2 hcoeff
  have hzero := quad_value_mul_conj (z - w)
  rw [hv, zero_mul] at hzero
  exact hnorm (Int.cast_eq_zero.mp hzero.symm)

/-- A finite integer linear combination of quadratic values over a common
denominator evaluates by summing their integer numerator pairs first. -/
theorem sum_mul_quad_value_div {ι : Type*} (s : Finset ι) (n : ι → ℤ)
    (z : ι → ℤ × ℤ) (d : ℝ) :
    (∑ i ∈ s, (n i : ℝ) * (quadValue (z i) / d)) =
      quadValue (∑ i ∈ s, n i • z i) / d := by
  have hsum : quadValue (∑ i ∈ s, n i • z i) = ∑ i ∈ s, quadValue (n i • z i) :=
    map_sum quadValueAddHom (fun i => n i • z i) s
  simp only [hsum, quad_value_zsmul, div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]

/-- The temporal frequency evaluates the angular label over the denominator `10 * N`. -/
theorem angular_temporal_eq_quad_value_div (N : ℕ) (i : AngularIndex N) :
    angularTemporal N i = quadValue (angularLabel N i) / (10 * (N : ℝ)) := by
  simp only [angularTemporal, angularVector, quadValue, add_div, mul_div_assoc]

/-- The planar wave vector scales each angular label coordinate by `Λ / (10 * N)`. -/
theorem angular_wave_vector_eq_label_div (N : ℕ) (Λ : ℝ) (i : AngularIndex N) :
    angularWaveVector N Λ i =
      (Λ * (angularLabel N i).1 / (10 * (N : ℝ)),
        Λ * (angularLabel N i).2 / (10 * (N : ℝ))) := by
  change (Λ * ((angularLabel N i).1 / (10 * (N : ℝ))),
    Λ * ((angularLabel N i).2 / (10 * (N : ℝ)))) = _
  simp only [mul_div_assoc]

/-- Each radial generator at a natural scale is a quadratic fraction. -/
theorem angular_radial_quad_fraction (N Λ : ℕ) (i : AngularIndex N) :
    QuadFraction (angularRadial N Λ i) := by
  have hden : QuadFraction (10 * (N : ℝ)) :=
    (QuadFraction.natCast 10).mul (QuadFraction.natCast N)
  have htemporal : QuadFraction (angularTemporal N i) := by
    rw [angular_temporal_eq_quad_value_div, quadValue]
    exact ((QuadFraction.intCast _).add
      (QuadFraction.sqrt_two.mul (QuadFraction.intCast _))).div hden
  rw [angularRadial, radialFrequency, planarNormSq, angular_wave_vector_eq_label_div]
  have hcoord (m : ℤ) : QuadFraction ((Λ : ℝ) * m / (10 * (N : ℝ))) :=
    ((QuadFraction.natCast Λ).mul (QuadFraction.intCast m)).div hden
  exact (((hcoord _).pow 2).add ((hcoord _).pow 2)).div
    ((QuadFraction.natCast 4).mul htemporal)

/-- One positive natural denominator works for all radial generators and for
every integer linear combination of them. -/
theorem angular_radial_common_denominator (N Λ : ℕ) :
    ∃ (d : ℕ) (z : AngularIndex N → ℤ × ℤ), 0 < d ∧
      (∀ i, angularRadial N Λ i = quadValue (z i) / (d : ℝ)) ∧
      (∀ n : AngularIndex N → ℤ,
        (∑ i, (n i : ℝ) * angularRadial N Λ i) =
          quadValue (∑ i, n i • z i) / (d : ℝ)) := by
  obtain ⟨d, z, hd, hz⟩ :=
    QuadFraction.common_denominator (angularRadial N Λ) (angular_radial_quad_fraction N Λ)
  refine ⟨d, z, hd, hz, fun n => ?_⟩
  simp only [hz, sum_mul_quad_value_div]

/-- The temporal combination evaluates the same integer combination of angular labels. -/
theorem sum_mul_angular_temporal (N : ℕ) (n : AngularIndex N → ℤ) :
    (∑ i, (n i : ℝ) * angularTemporal N i) =
      quadValue (∑ i, n i • angularLabel N i) / (10 * (N : ℝ)) := by
  simp only [angular_temporal_eq_quad_value_div, sum_mul_quad_value_div]

private noncomputable def scaledLabelAddHom (N : ℕ) (Λ : ℝ) : (ℤ × ℤ) →+ (ℝ × ℝ) where
  toFun m := (Λ * (m.1 : ℝ) / (10 * (N : ℝ)), Λ * (m.2 : ℝ) / (10 * (N : ℝ)))
  map_zero' := by
    exact Prod.ext (by simp) (by simp)
  map_add' := by
    intro m k
    apply Prod.ext <;>
      simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, mul_add, add_div]

/-- The planar combination scales the coordinates of the same integer
combination of angular labels. -/
theorem sum_zsmul_angular_wave_vector (N : ℕ) (Λ : ℝ) (n : AngularIndex N → ℤ) :
    (∑ i, n i • angularWaveVector N Λ i) =
      let m := ∑ i, n i • angularLabel N i
      (Λ * (m.1 : ℝ) / (10 * (N : ℝ)), Λ * (m.2 : ℝ) / (10 * (N : ℝ))) := by
  change _ = scaledLabelAddHom N Λ (∑ i, n i • angularLabel N i)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul, angular_wave_vector_eq_label_div]
  rfl

end NLW
