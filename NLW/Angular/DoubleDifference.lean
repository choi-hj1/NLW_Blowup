module

public import NLW.Angular.CubicTaylor
public import NLW.Angular.Stencil
public import NLW.Angular.ZonalMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cubic approximation to two zonal differences -/

public section

open Set

namespace NLW

/-- The eigenvalue is nondecreasing as the degree increases. -/
theorem monotone_zonalEigen (h : ℝ) : Monotone (zonalEigen h) := by
  intro i j hij
  have hcast : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
  unfold zonalEigen
  calc
    _ = h ^ 2 * ((i : ℝ) * ((i : ℝ) + 1)) := mul_assoc _ _ _
    _ ≤ h ^ 2 * ((j : ℝ) * ((j : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hcast (add_le_add hcast le_rfl) (by positivity) (Nat.cast_nonneg _))
        (sq_nonneg h)
    _ = _ := (mul_assoc _ _ _).symm

private theorem zonal_difference_twice_centered_cubic (h : ℝ) (l : ℕ)
    (c₀ c₁ c₂ c₃ : ℝ) :
    (let δ := fun j => zonalEigen h j - zonalEigen h l
     let P := fun j => c₀ + c₁ * δ j + c₂ * δ j ^ 2 + c₃ * δ j ^ 3
     zonalDifference (zonalDifference P) l) =
      c₂ * (16 * h ^ 4) + c₃ * (96 * h ^ 4 * zonalEigen h l + 128 * h ^ 6) := by
  let δ := fun j => zonalEigen h j - zonalEigen h l
  let P := fun j => c₀ + c₁ * δ j + c₂ * δ j ^ 2 + c₃ * δ j ^ 3
  change zonalDifference (zonalDifference P) l = _
  have hpoly : P = c₀ • (fun j => δ j ^ (0 : ℕ)) + c₁ • (fun j => δ j ^ (1 : ℕ)) +
      c₂ • (fun j => δ j ^ 2) + c₃ • (fun j => δ j ^ 3) := by
    funext j
    simp only [P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one]
  rw [hpoly]
  simp only [zonal_difference_add, zonal_difference_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    δ, zonal_difference_twice_centered_pow_zero, zonal_difference_twice_centered_pow_one,
    zonal_difference_twice_centered_pow_two, zonal_difference_twice_centered_pow_three,
    mul_zero, zero_add]

/-- A bound on the difference from a centered cubic on the radius-two stencil
controls the error in its twice-differenced value. -/
theorem abs_zonal_difference_twice_sub_centered_cubic_le (h : ℝ) (l : ℕ)
    {a : ℕ → ℝ} {c₀ c₁ c₂ c₃ A : ℝ}
    (hrem : ∀ j, l - 2 ≤ j → j ≤ l + 2 →
      let d := zonalEigen h j - zonalEigen h l
      |a j - (c₀ + c₁ * d + c₂ * d ^ 2 + c₃ * d ^ 3)| ≤ A) :
    |zonalDifference (zonalDifference a) l -
      (c₂ * (16 * h ^ 4) + c₃ * (96 * h ^ 4 * zonalEigen h l + 128 * h ^ 6))| ≤ 4 * A := by
  let P := fun j =>
    let d := zonalEigen h j - zonalEigen h l
    c₀ + c₁ * d + c₂ * d ^ 2 + c₃ * d ^ 3
  have hP : zonalDifference (zonalDifference P) l =
      c₂ * (16 * h ^ 4) + c₃ * (96 * h ^ 4 * zonalEigen h l + 128 * h ^ 6) :=
    zonal_difference_twice_centered_cubic h l c₀ c₁ c₂ c₃
  have h := abs_zonal_difference_twice_le (a := a - P) (l := l) hrem
  rw [zonal_difference_sub, zonal_difference_sub, Pi.sub_apply, hP] at h
  exact h

/-- For a `C⁴` multiplier, two zonal differences are given to cubic order by
the local second and third derivatives, with a fourth-order remainder. -/
theorem abs_zonal_difference_twice_sub_cubic_taylor_le {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m)
    {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) (l : ℕ) {B : ℝ}
    (hB : ∀ x ∈ Icc (zonalEigen h (l - 2)) (zonalEigen h (l + 2)),
      |deriv (deriv (deriv (deriv m))) x| ≤ B) :
    let z := zonalEigen h l
    |zonalDifference (zonalDifference (fun j => m (zonalEigen h j))) l -
      (8 * h ^ 4 * deriv (deriv m) z +
        (16 * h ^ 4 * z + (64 / 3) * h ^ 6) * deriv (deriv (deriv m)) z)| ≤
      4 * 2401 * B * h ^ 4 * (1 + z) ^ 2 := by
  intro z
  have hz : z ∈ Icc (zonalEigen h (l - 2)) (zonalEigen h (l + 2)) :=
    ⟨monotone_zonalEigen h (by omega), monotone_zonalEigen h (by omega)⟩
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB z hz)
  let A := B * (2401 * h ^ 4 * (1 + z) ^ 2)
  have hrem (j : ℕ) (hj₁ : l - 2 ≤ j) (hj₂ : j ≤ l + 2) :
      let d := zonalEigen h j - z
      |m (zonalEigen h j) - (m z + deriv m z * d + deriv (deriv m) z / 2 * d ^ 2 +
        deriv (deriv (deriv m)) z / 6 * d ^ 3)| ≤ A := by
    have hj := uIcc_subset_Icc hz ⟨monotone_zonalEigen h hj₁, monotone_zonalEigen h hj₂⟩
    exact (abs_cubic_taylor_error_le hm (fun x hx => hB x (hj hx))).trans
      (mul_le_mul_of_nonneg_left (zonal_eigen_sub_pow_four_le hh hh₂ hj₁ hj₂) hB₀)
  have hestimate := abs_zonal_difference_twice_sub_centered_cubic_le h l hrem
  have hmain :
      deriv (deriv m) z / 2 * (16 * h ^ 4) +
        deriv (deriv (deriv m)) z / 6 * (96 * h ^ 4 * z + 128 * h ^ 6) =
      8 * h ^ 4 * deriv (deriv m) z +
        (16 * h ^ 4 * z + (64 / 3) * h ^ 6) * deriv (deriv (deriv m)) z := by ring
  change |zonalDifference (zonalDifference (fun j => m (zonalEigen h j))) l -
    (deriv (deriv m) z / 2 * (16 * h ^ 4) +
      deriv (deriv (deriv m)) z / 6 * (96 * h ^ 4 * z + 128 * h ^ 6))| ≤ 4 * A at hestimate
  rw [hmain] at hestimate
  exact hestimate.trans_eq (by dsimp only [A]; ring)

end NLW
