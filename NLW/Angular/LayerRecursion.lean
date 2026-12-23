module

public import NLW.Angular.LogCoefficient
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.Derivation.Basic

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Formal departure-layer recursion

Formal series are represented by their coefficient sequences. The singular
transport is shifted up by one index when extracting the Laurent residual.
-/

public section

open Finset

namespace NLW

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The coefficient of a product of formal series. -/
@[expose] def layerCauchyCoeff (u v : ℕ → A) (n : ℕ) : A :=
  ∑ i ∈ range (n + 1), u i * v (n - i)

/-- Multiplication of a formal series by its parameter. -/
@[expose] def layerShift (u : ℕ → A) : ℕ → A
  | 0 => 0
  | n + 1 => u n

/-- Taylor substitution at the degree-zero velocity. The Taylor coefficients
already include the reciprocal factorials. -/
@[expose] def layerTaylorCoeff (a u : ℕ → A) (n : ℕ) : A :=
  ∑ k ∈ range (n + 1), a k *
    cauchyPowCoeff (fun i ↦ if i = 0 then 0 else u i) k n

/-- Coefficient operators and frozen Taylor data of the departure layer. -/
structure LayerFormalData (A : Type*) [CommRing A] [Algebra ℚ A] where
  /-- The angle-independent leading radial parameter. -/
  gamma : A
  /-- The oscillatory part of the leading zeroth-order coefficient. -/
  z : A
  /-- Radial differentiation at fixed angles and slow label. -/
  radial : Derivation ℚ A A
  /-- The singular fast transport `∂_Ω`. -/
  fast : Derivation ℚ A A
  /-- The regular fast-angle transport correction. -/
  angularTransport : A →ₗ[ℚ] A
  /-- The slow transport correction preceded by the formal parameter. -/
  slowTransport : A →ₗ[ℚ] A
  /-- The degree-zero angular Laplacian K². -/
  angularSquare : A →ₗ[ℚ] A
  /-- The degree-one part of the expanded angular Laplacian. -/
  mixedSquare : A →ₗ[ℚ] A
  /-- The degree-two part of the expanded angular Laplacian. -/
  slowSquare : A →ₗ[ℚ] A
  /-- The linear coefficient of the normalized graph speed. -/
  speedCorrection : A
  /-- The Taylor coefficients in velocity of the radial remainder. -/
  radialTaylor : ℕ → A
  /-- The Taylor coefficients in velocity of the zeroth-order remainder. -/
  zerothTaylor : ℕ → A

namespace LayerFormalData

variable (L : LayerFormalData A)

local notation "½ₐ" => algebraMap ℚ A (1 / 2 : ℚ)

/-- The remainder before multiplication by the formal parameter. The angular
part expands the product of the graph speed and the angular Laplacian. -/
@[expose] def remainderCoeff (u h : ℕ → A) (n : ℕ) : A :=
  layerCauchyCoeff (layerTaylorCoeff L.radialTaylor u) (fun i ↦ L.radial (u i)) n +
  layerCauchyCoeff (layerTaylorCoeff L.zerothTaylor u) u n +
  L.slowTransport (u n) -
  ½ₐ * (L.mixedSquare (h n) + layerShift (fun i ↦ L.slowSquare (h i)) n +
    L.speedCorrection * (L.angularSquare (h n) +
      layerShift (fun i ↦ L.mixedSquare (h i)) n +
      layerShift (layerShift (fun i ↦ L.slowSquare (h i))) n))

/-- The degree-j velocity residual, including the contribution of the
singular transport from velocity degree j+1. -/
@[expose] def residualCoeff (u h : ℕ → A) (j : ℕ) : A :=
  L.fast (u (j + 1)) + L.gamma * L.radial (u j) +
  layerCauchyCoeff u (fun i ↦ L.radial (u i)) j +
  (-1 + 2 * L.z) * u j + L.angularTransport (u j) -
  ½ₐ * L.angularSquare (h j) + layerShift (L.remainderCoeff u h) j

/-- The radial derivative of the potential is one half of the graph speed
times the velocity series. -/
@[expose] def potentialRhsCoeff (u : ℕ → A) (j : ℕ) : A :=
  ½ₐ * (u j + L.speedCorrection * layerShift u j)

omit [Algebra ℚ A] in
private theorem taylor_congr (a : ℕ → A) {u v : ℕ → A} {n : ℕ}
    (hu : ∀ i ≤ n, u i = v i) :
    layerTaylorCoeff a u n = layerTaylorCoeff a v n := by
  unfold layerTaylorCoeff
  apply sum_congr rfl
  intro k _
  congr 1
  by_cases hk : k = 0
  · simp only [hk, cauchyPowCoeff_zero]
  apply cauchyPowCoeff_eq_of_agree_below (cutoff := n + 1)
  · simp
  · simp
  · intro i hi
    rw [hu i (Nat.le_of_lt_succ hi)]
  · omega

omit [Algebra ℚ A] in
private theorem cauchy_congr {u v u' v' : ℕ → A} {n : ℕ}
    (hu : ∀ i ≤ n, u i = u' i) (hv : ∀ i ≤ n, v i = v' i) :
    layerCauchyCoeff u v n = layerCauchyCoeff u' v' n := by
  apply sum_congr rfl
  intro i hi
  rw [hu i (Nat.le_of_lt_succ (mem_range.mp hi)), hv _ (Nat.sub_le _ _)]

omit [Algebra ℚ A] in
private theorem shift_congr {u v : ℕ → A} {n : ℕ} (hu : ∀ i ≤ n, u i = v i) :
    layerShift u n = layerShift v n := by
  cases n with
  | zero => rfl
  | succ n => exact hu n (Nat.le_succ n)

private theorem remainder_congr {u v h g : ℕ → A} {n : ℕ}
    (hu : ∀ i ≤ n, u i = v i) (hh : ∀ i ≤ n, h i = g i) :
    L.remainderCoeff u h n = L.remainderCoeff v g n := by
  have hr := cauchy_congr (n := n)
    (fun i hi ↦ taylor_congr L.radialTaylor (fun k hk ↦ hu k (hk.trans hi)))
    (fun i hi ↦ congrArg L.radial (hu i hi))
  have hc := cauchy_congr (n := n)
    (fun i hi ↦ taylor_congr L.zerothTaylor (fun k hk ↦ hu k (hk.trans hi))) hu
  unfold remainderCoeff
  rw [hr, hc, hu n le_rfl, hh n le_rfl,
    shift_congr (fun i hi ↦ congrArg L.slowSquare (hh i hi)),
    shift_congr (fun i hi ↦ congrArg L.mixedSquare (hh i hi)),
    shift_congr (fun _ hi ↦ shift_congr (fun i hj ↦ congrArg L.slowSquare (hh i (hj.trans hi))))]

/-- The parameter times the remainder uses only inputs strictly below the
residual degree. -/
theorem shifted_remainder_congr {u v h g : ℕ → A} {j : ℕ}
    (hu : ∀ i < j, u i = v i) (hh : ∀ i < j, h i = g i) :
    layerShift (L.remainderCoeff u h) j = layerShift (L.remainderCoeff v g) j := by
  cases j with
  | zero => rfl
  | succ j =>
    exact L.remainder_congr (fun i hi ↦ hu i (Nat.lt_succ_of_le hi))
      (fun i hi ↦ hh i (Nat.lt_succ_of_le hi))

/-- The forcing after isolating the current mean. It uses the given
nonconstant part and earlier inputs. -/
@[expose] def knownCoeff (u h : ℕ → A) (j : ℕ) (v : A) : A :=
  (L.gamma + u 0) * L.radial v + (L.radial (u 0) - 1 + 2 * L.z) * v +
  L.angularTransport v + (∑ i ∈ Ico 1 j, u i * L.radial (u (j - i))) +
  layerShift (L.remainderCoeff u h) j

/-- Holding the current nonconstant part fixed, earlier inputs determine
the forcing. -/
theorem knownCoeff_congr {u u' h h' : ℕ → A} {j : ℕ} (hj : 0 < j) (v : A)
    (hu : ∀ i < j, u i = u' i) (hh : ∀ i < j, h i = h' i) :
    L.knownCoeff u h j v = L.knownCoeff u' h' j v := by
  have hs : (∑ i ∈ Ico 1 j, u i * L.radial (u (j - i))) =
      ∑ i ∈ Ico 1 j, u' i * L.radial (u' (j - i)) := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    rw [hu i hi₂, hu (j - i) (by omega)]
  unfold knownCoeff
  rw [hu 0 hj, hs, L.shifted_remainder_congr hu hh]

private theorem cauchy_endpoints (u : ℕ → A) {j : ℕ} (hj : 0 < j) :
    layerCauchyCoeff u (fun i ↦ L.radial (u i)) j =
      u 0 * L.radial (u j) + u j * L.radial (u 0) +
        ∑ i ∈ Ico 1 j, u i * L.radial (u (j - i)) := by
  rw [layerCauchyCoeff, sum_range_succ, Nat.sub_self, ← Nat.Ico_zero_eq_range,
    sum_eq_sum_Ico_succ_bot hj, Nat.sub_zero]
  ac_rfl

/-- Splitting the current velocity isolates the mean linearization, retains
the oscillatory term 2Zb, and leaves the angular potential term −½K²h. -/
theorem residualCoeff_eq_of_split (u h : ℕ → A) {j : ℕ} (hj : 0 < j)
    {b v : A} (hu : u j = b + v) (hTb : L.angularTransport b = 0) :
    L.residualCoeff u h j =
      L.fast (u (j + 1)) +
        ((L.gamma + u 0) * L.radial b + (L.radial (u 0) - 1) * b) +
        2 * L.z * b + L.knownCoeff u h j v - ½ₐ * L.angularSquare (h j) := by
  unfold residualCoeff knownCoeff
  rw [L.cauchy_endpoints u hj, hu, map_add, map_add, hTb, zero_add]
  ring

end LayerFormalData

/-- The torus mean is linear over the angle-independent subalgebra. The other
fields express the averaging and differentiation rules used by the recursion. -/
structure LayerMeanRules (L : LayerFormalData A) (B : Subalgebra ℚ A) where
  /-- Averaging in the fast angles. -/
  mean : A →ₗ[B] A
  /-- The mean takes values in the angle-independent subalgebra. -/
  mean_mem (x : A) : mean x ∈ B
  /-- Averaging fixes the angle-independent subalgebra. -/
  mean_const {x : A} : x ∈ B → mean x = x
  /-- Radial differentiation preserves angle independence. -/
  radial_mem {x : A} : x ∈ B → L.radial x ∈ B
  /-- Regular fast-angle transport kills angle-independent elements. -/
  angular_const {x : A} : x ∈ B → L.angularTransport x = 0
  /-- Singular fast transport kills angle-independent elements. -/
  fast_const {x : A} : x ∈ B → L.fast x = 0
  /-- Singular fast transport has zero mean. -/
  mean_fast (x : A) : mean (L.fast x) = 0
  /-- The leading angular Laplacian has zero mean. -/
  mean_square (x : A) : mean (L.angularSquare x) = 0
  /-- The oscillatory zeroth-order coefficient has zero mean. -/
  mean_z : mean L.z = 0

namespace LayerMeanRules

variable {L : LayerFormalData A} {B : Subalgebra ℚ A} (M : LayerMeanRules L B)

local notation "½ₐ" => algebraMap ℚ A (1 / 2 : ℚ)

private theorem mean_mul_const {a : A} (ha : a ∈ B) (x : A) :
    M.mean (a * x) = a * M.mean x := by
  simpa only [Subalgebra.smul_def, smul_eq_mul, RingHom.id_apply] using
    M.mean.map_smul (⟨a, ha⟩ : B) x

private theorem mean_two_z_mul {b : A} (hb : b ∈ B) :
    M.mean (2 * L.z * b) = 0 := by
  have h₂ : (2 : A) ∈ B := by
    simpa only [one_add_one_eq_two] using B.add_mem B.one_mem B.one_mem
  rw [show (2 : A) * L.z * b = (2 * b) * L.z by ring,
    M.mean_mul_const (B.mul_mem h₂ hb), M.mean_z, mul_zero]

private theorem mean_half_square (h : A) :
    M.mean (½ₐ * L.angularSquare h) = 0 := by
  rw [M.mean_mul_const (B.algebraMap_mem _), M.mean_square, mul_zero]

/-- Splitting off the current mean yields the scalar radial linearization
forced by the negative mean of the known coefficient. -/
theorem mean_residualCoeff (hΓ : L.gamma ∈ B) (u h : ℕ → A) (h₀ : u 0 ∈ B)
    {j : ℕ} (hj : 0 < j) :
    let b := M.mean (u j)
    let v := u j - b
    M.mean (L.residualCoeff u h j) =
      (L.gamma + u 0) * L.radial b + (L.radial (u 0) - 1) * b +
        M.mean (L.knownCoeff u h j v) := by
  intro b v
  have hb : b ∈ B := M.mean_mem _
  have hs : u j = b + v := by dsimp [v]; ring
  have hm : (L.gamma + u 0) * L.radial b + (L.radial (u 0) - 1) * b ∈ B :=
    B.add_mem (B.mul_mem (B.add_mem hΓ h₀) (M.radial_mem hb))
      (B.mul_mem (B.sub_mem (M.radial_mem h₀) B.one_mem) hb)
  rw [L.residualCoeff_eq_of_split u h hj hs (M.angular_const hb)]
  simp only [map_add, map_sub, M.mean_fast, M.mean_const hm, M.mean_two_z_mul hb,
    M.mean_half_square, zero_add, add_zero, sub_zero]

/-- At positive degree the full residual vanishes exactly when the mean solves its scalar radial
equation and `∂_Ω` of the next nonconstant coefficient equals the centered forcing, including the
current angular potential term. -/
theorem residualCoeff_eq_zero_iff (hΓ : L.gamma ∈ B) (u h : ℕ → A) (h₀ : u 0 ∈ B)
    {j : ℕ} (hj : 0 < j) :
    let b := M.mean (u j)
    let v := u j - b
    let F := L.knownCoeff u h j v
    L.residualCoeff u h j = 0 ↔
      ((L.gamma + u 0) * L.radial b + (L.radial (u 0) - 1) * b = -M.mean F) ∧
      (L.fast (u (j + 1) - M.mean (u (j + 1))) =
        -(F - M.mean F) - 2 * L.z * b + ½ₐ * L.angularSquare (h j)) := by
  intro b v F
  have hb : b ∈ B := M.mean_mem _
  have hs : u j = b + v := by dsimp [v]; ring
  have hp := M.mean_residualCoeff hΓ u h h₀ hj
  change M.mean (L.residualCoeff u h j) = _ + M.mean F at hp
  have hr := L.residualCoeff_eq_of_split u h hj hs (M.angular_const hb)
  change L.residualCoeff u h j = _ + _ + _ + F - _ at hr
  rw [map_sub, M.fast_const (M.mean_mem _), sub_zero]
  constructor
  · intro hzero
    have hmean := hp
    rw [hzero, map_zero] at hmean
    have hbEq : (L.gamma + u 0) * L.radial b + (L.radial (u 0) - 1) * b =
        -M.mean F := by
      rw [eq_neg_iff_add_eq_zero]
      exact hmean.symm
    refine ⟨hbEq, ?_⟩
    rw [hzero, hbEq] at hr
    linear_combination -hr
  · rintro ⟨hmean, hfast⟩
    rw [hr, hmean, hfast]
    ring

/-- The next fast forcing has zero mean, so any right inverse of `∂_Ω` on the zero-mean subspace can
be applied after the current mean and potential are fixed. -/
theorem mean_next_fast_source (u h : ℕ → A) (j : ℕ) :
    let b := M.mean (u j)
    let F := L.knownCoeff u h j (u j - b)
    M.mean (-(F - M.mean F) - 2 * L.z * b + ½ₐ * L.angularSquare (h j)) = 0 := by
  intro b F
  have hb : b ∈ B := M.mean_mem _
  simp only [map_add, map_sub, map_neg, M.mean_const (M.mean_mem F),
    M.mean_two_z_mul hb, M.mean_half_square, sub_self, neg_zero, add_zero]

/-- After solving the current mean equation and choosing the current potential, surjectivity of
`∂_Ω` onto zero-mean elements suffices to cancel this degree. The update changes only the next
velocity coefficient, whose mean is free. -/
theorem exists_update_next_of_mean (hΓ : L.gamma ∈ B)
    (hinv : ∀ q, M.mean q = 0 → ∃ w, L.fast w = q)
    (u h : ℕ → A) (h₀ : u 0 ∈ B) {j : ℕ} (hj : 0 < j)
    {c : A} (hc : c ∈ B)
    (hmean : let b := M.mean (u j)
      (L.gamma + u 0) * L.radial b + (L.radial (u 0) - 1) * b =
        -M.mean (L.knownCoeff u h j (u j - b))) :
    ∃ w, M.mean w = c ∧ L.residualCoeff (Function.update u (j + 1) w) h j = 0 := by
  let b := M.mean (u j)
  let F := L.knownCoeff u h j (u j - b)
  let q := -(F - M.mean F) - 2 * L.z * b + ½ₐ * L.angularSquare (h j)
  obtain ⟨w, hw⟩ := hinv q (M.mean_next_fast_source u h j)
  let w' := w - M.mean w + c
  have hmw : M.mean w' = c := by
    simp only [w', map_add, map_sub, M.mean_const (M.mean_mem w), M.mean_const hc,
      sub_self, zero_add]
  have hfw : L.fast w' = q := by
    simp only [w', map_add, map_sub, M.fast_const (M.mean_mem w), M.fast_const hc,
      sub_zero, add_zero, hw]
  let u' := Function.update u (j + 1) w'
  have hagree (i : ℕ) (hi : i ≠ j + 1) : u' i = u i := Function.update_of_ne hi _ _
  have hzero : u' 0 = u 0 := hagree 0 (by omega)
  have hcurr : u' j = u j := hagree j (by omega)
  have hnext : u' (j + 1) = w' := Function.update_self _ _ _
  have hknown : L.knownCoeff u' h j (u j - M.mean (u j)) = F :=
    L.knownCoeff_congr hj _ (fun i hi ↦ hagree i (by omega)) (fun _ _ ↦ rfl)
  refine ⟨w', hmw, (M.residualCoeff_eq_zero_iff hΓ u' h (hzero.symm ▸ h₀) hj).2 ?_⟩
  rw [hzero, hcurr, hknown, hnext, hmw, map_sub, M.fast_const hc, sub_zero, hfw]
  exact ⟨hmean, rfl⟩

end LayerMeanRules

namespace LayerFormalData

variable (L : LayerFormalData A)

local notation "½ₐ" => algebraMap ℚ A (1 / 2 : ℚ)

/-- The leading radial equation implies that the radial derivative of its
solution solves the homogeneous mean equation. -/
theorem radial_homogeneous_of_leading (u₀ : A) (hΓ : L.radial L.gamma = 0)
    (hu : (L.gamma + u₀) * L.radial u₀ = u₀) :
    (L.gamma + u₀) * L.radial (L.radial u₀) + (L.radial u₀ - 1) * L.radial u₀ = 0 := by
  have hd := congrArg L.radial hu
  rw [Derivation.leibniz, map_add, hΓ, zero_add, smul_eq_mul, smul_eq_mul] at hd
  linear_combination hd

/-- Once the current velocity is fixed, the radial equation for the current
potential has source (uⱼ + d₁uⱼ₋₁)/2. -/
theorem potentialRhsCoeff_succ (u : ℕ → A) (j : ℕ) :
    L.potentialRhsCoeff u (j + 1) =
      ½ₐ * (u (j + 1) + L.speedCorrection * u j) := rfl

/-- At degree zero, the leading radial equation cancels the angle-independent
terms and the first fast correction has source −2Zu₀. -/
theorem residualCoeff_zero_eq (u h : ℕ → A)
    (hu : (L.gamma + u 0) * L.radial (u 0) = u 0)
    (hTu : L.angularTransport (u 0) = 0) (hKh : L.angularSquare (h 0) = 0) :
    L.residualCoeff u h 0 = L.fast (u 1) + 2 * L.z * u 0 := by
  simp only [residualCoeff, layerCauchyCoeff, Nat.zero_add, sum_range_one, Nat.sub_zero,
    hTu, hKh, mul_zero, layerShift, add_zero, sub_zero]
  linear_combination hu

end LayerFormalData

end NLW
