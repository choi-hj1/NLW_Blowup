module

public import NLW.Angular.InwardProfileOperators
public import NLW.Angular.InwardScaleProducts

import NLW.Angular.JetMultipliers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Scaled jet bounds for the inward velocity factors

Axial differentiation costs one lattice weight, and slow differentiation costs
one joint jet order. The two terms of the oscillatory factor both retain
scale-one decay. The radial potential uses its differentiated growth order.
-/

public section

namespace NLW

open SlowProfile

noncomputable section

variable {a : ℝ}

private theorem jetSeminorm_two_mul_le (v : SlowProfile a) (k j : ℕ) (z : profileDomain a) :
    (2 * v).jetSeminorm k j z ≤ 2 * v.jetSeminorm k j z := by
  rw [two_mul, two_mul]
  exact jetSeminorm_add_le v v k j z

/-- The oscillatory factor combines an axial derivative with a slow derivative at
the preceding potential degree. At velocity degree one only the axial derivative occurs. -/
theorem jetSeminorm_inwardVelocityFactor_fast_le (P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 1 ≤ i) (k j : ℕ) (z : profileDomain a) :
    (inwardVelocityFactor (inwardProfileOperators a P d Λ) F H Gb i .fast).jetSeminorm k j z ≤
      2 * (|(d : ℝ)⁻¹| * (F (i - 1)).jetSeminorm k (j + 1) z +
        if 2 ≤ i then (F (i - 2)).jetSeminorm (k + 1) j z else 0) := by
  simp only [inwardVelocityFactor, profileVelocity, ite_eq_left hi, profilePotential,
    Pi.zero_apply, zero_add, inwardProfileOperators, Derivation.coeFn_coe]
  have hf := (jetSeminorm_two_mul_le (fastAxialDerivation d (F (i - 1))) k j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_fastAxialDerivation_le d _ k j z) zero_le_two)
  by_cases hs : 2 ≤ i
  · rw [ite_eq_left hs, ite_eq_left hs, mul_add]
    exact (jetSeminorm_add_le _ _ k j z).trans (add_le_add hf
      ((jetSeminorm_two_mul_le (kappaDerivation a (F (i - 2))) k j z).trans
        (mul_le_mul_of_nonneg_left (jetSeminorm_kappaDerivation_le _ k j z) zero_le_two)))
  · simpa only [ite_eq_right hs, add_zero] using hf

/-- The slow nonradial factor uses one additional joint derivative of the slow potential. -/
theorem jetSeminorm_inwardVelocityFactor_slow_le (P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 2 ≤ i) (k j : ℕ) (z : profileDomain a) :
    (inwardVelocityFactor (inwardProfileOperators a P d Λ) F H Gb i .slow).jetSeminorm k j z ≤
      2 * (H (i - 2)).jetSeminorm (k + 1) j z := by
  simp only [inwardVelocityFactor, profileVelocity, Pi.zero_apply, map_zero, mul_zero, ite_self,
    zero_add, ite_eq_left hi, profilePotential, add_zero, inwardProfileOperators,
    Derivation.coeFn_coe]
  exact (jetSeminorm_two_mul_le _ k j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_kappaDerivation_le _ k j z) zero_le_two)

/-- The radial factor uses one additional joint derivative of the radial potential. -/
theorem jetSeminorm_inwardVelocityFactor_radial_le (P d Λ : ℕ) (F H Gb : ℕ → SlowProfile a)
    {i : ℕ} (hi : 2 ≤ i) (k j : ℕ) (z : profileDomain a) :
    (inwardVelocityFactor (inwardProfileOperators a P d Λ) F H Gb i .radial).jetSeminorm k j z ≤
      2 * (Gb (i - 2)).jetSeminorm (k + 1) j z := by
  simp only [inwardVelocityFactor, profileVelocity, Pi.zero_apply, map_zero, mul_zero, ite_self,
    zero_add, ite_eq_left hi, profilePotential, add_zero, inwardProfileOperators,
    Derivation.coeFn_coe]
  exact (jetSeminorm_two_mul_le _ k j z).trans
    (mul_le_mul_of_nonneg_left (jetSeminorm_kappaDerivation_le _ k j z) zero_le_two)

/-- Potential jet bounds imply all three input bounds for the inward logarithmic product
estimate simultaneously, at every jet order up to `n`. The common velocity constant
depends only on the potential constants and the fixed axial denominator. The radial
input controls the positive-order jets of the potential, since differentiation
removes the additive normalization and lowers the radial degree. -/
theorem inwardVelocityFactor_bounds_of_potential_jets (P d Λ : ℕ)
    (F H Gb : ℕ → SlowProfile a) (u n j h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D CF CH CG : ℝ} (hD : 1 ≤ D) (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG)
    (hF : ∀ m, m + 1 < u → ∀ k ≤ n + 1, ∀ w ≤ j + 1,
      (F m).jetSeminorm k w z ≤ CF * D ^ (8 * m) / (1 + z.val.1) ^ (2 * u + h))
    (hH : ∀ m, m + 2 < u → ∀ k ≤ n + 1,
      (H m).jetSeminorm k j z ≤ CH * D ^ (8 * m + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * u + h))
    (hGb : ∀ m, m + 2 < u → ∀ k ≤ n,
      (Gb m).jetSeminorm (k + 1) j z ≤ CG * (1 + z.val.1) ^ m) :
    let O := inwardProfileOperators a P d Λ
    let C := 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + 2 * CG
    (∀ i < u, ∀ k ≤ n, (inwardVelocityFactor O F H Gb i .fast).jetSeminorm k j z ≤
      C * D ^ (8 * (i - 1)) / (1 + z.val.1) ^ (2 * u + h)) ∧
    (∀ i < u, ∀ k ≤ n, (inwardVelocityFactor O F H Gb i .slow).jetSeminorm k j z ≤
      C * D ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * u + h)) ∧
    (∀ i < u, ∀ k ≤ n, (inwardVelocityFactor O F H Gb i .radial).jetSeminorm k j z ≤
      C * (1 + z.val.1) ^ (i - 2)) := by
  let C := 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + 2 * CG
  have hfC : 2 * (|(d : ℝ)⁻¹| + 1) * CF ≤ C := by
    dsimp only [C]
    linarith only [hCH, hCG]
  have hsC : 2 * CH ≤ C := by
    dsimp only [C]
    have hf : 0 ≤ 2 * (|(d : ℝ)⁻¹| + 1) * CF := by positivity
    linarith only [hf, hCG]
  have hgC : 2 * CG ≤ C := by
    dsimp only [C]
    have hf : 0 ≤ 2 * (|(d : ℝ)⁻¹| + 1) * CF := by positivity
    linarith only [hf, hCH]
  have hC : 0 ≤ C := (by positivity : 0 ≤ 2 * CH).trans hsC
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hx : 0 ≤ 1 + z.val.1 := by positivity
  have hxD : 0 ≤ 1 + z.val.1 / D ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro i hi k hk
    by_cases hi₁ : 1 ≤ i
    · refine (jetSeminorm_inwardVelocityFactor_fast_le P d Λ F H Gb hi₁ k j z).trans ?_
      let A := CF * D ^ (8 * (i - 1)) / (1 + z.val.1) ^ (2 * u + h)
      have hA : 0 ≤ A := by
        dsimp only [A]
        positivity
      have hf : (F (i - 1)).jetSeminorm k (j + 1) z ≤ A :=
        hF _ (by omega) _ (by omega) _ le_rfl
      have hs : (if 2 ≤ i then (F (i - 2)).jetSeminorm (k + 1) j z else 0) ≤ A := by
        split
        · refine (hF _ (by omega) _ (by omega) _ (Nat.le_succ j)).trans ?_
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hD (by omega)) hCF) (pow_nonneg hx _)
        · exact hA
      calc
        _ ≤ 2 * (|(d : ℝ)⁻¹| * A + A) := mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hf (abs_nonneg _)) hs) zero_le_two
        _ = (2 * (|(d : ℝ)⁻¹| + 1) * CF) * D ^ (8 * (i - 1)) /
            (1 + z.val.1) ^ (2 * u + h) := by
          dsimp only [A]
          ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hfC (pow_nonneg hD₀ _)) (pow_nonneg hx _)
    · rw [inwardVelocityFactor_eq_zero_of_lt _ _ _ _ i .fast (Nat.lt_of_not_ge hi₁),
        jetSeminorm_zero]
      exact div_nonneg (mul_nonneg hC (pow_nonneg hD₀ _)) (pow_nonneg hx _)
  · intro i hi k hk
    by_cases hi₂ : 2 ≤ i
    · refine (jetSeminorm_inwardVelocityFactor_slow_le P d Λ F H Gb hi₂ k j z).trans ?_
      calc
        _ ≤ 2 * (CH * D ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * u + h)) :=
          mul_le_mul_of_nonneg_left (hH _ (by omega) _ (by omega)) zero_le_two
        _ ≤ _ := by
          rw [← mul_div_assoc, ← mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsC (pow_nonneg hD₀ _))
            (pow_nonneg hxD _)
    · rw [inwardVelocityFactor_eq_zero_of_lt _ _ _ _ i .slow (Nat.lt_of_not_ge hi₂),
        jetSeminorm_zero]
      exact div_nonneg (mul_nonneg hC (pow_nonneg hD₀ _)) (pow_nonneg hxD _)
  · intro i hi k hk
    by_cases hi₂ : 2 ≤ i
    · refine (jetSeminorm_inwardVelocityFactor_radial_le P d Λ F H Gb hi₂ k j z).trans ?_
      calc
        _ ≤ 2 * (CG * (1 + z.val.1) ^ (i - 2)) :=
          mul_le_mul_of_nonneg_left (hGb _ (by omega) _ hk) zero_le_two
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hgC (pow_nonneg hx _)
    · rw [inwardVelocityFactor_eq_zero_of_lt _ _ _ _ i .radial (Nat.lt_of_not_ge hi₂),
        jetSeminorm_zero]
      exact mul_nonneg hC (pow_nonneg hx _)

/-- For a family of potentials on scales `D ≥ 1`, uniformly bounded input jets give
the two decay bounds for the actual radial-subtracted logarithmic coefficient,
with one common budget independent of `D`. -/
theorem jetSeminorm_inward_logCoeff_sub_radial_le_of_uniform_potential_jets (P d Λ : ℕ)
    (F H Gb : ℝ → ℕ → SlowProfile a) (u n j h : ℕ) {CF CH CG : ℝ}
    (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG)
    (hF : ∀ D : ℝ, 1 ≤ D → ∀ (z : profileDomain a), 0 ≤ z.val.1 →
      ∀ m, m + 1 < u → ∀ k ≤ n + 1, ∀ w ≤ j + 1,
      (F D m).jetSeminorm k w z ≤ CF * D ^ (8 * m) / (1 + z.val.1) ^ (2 * u + h))
    (hH : ∀ D : ℝ, 1 ≤ D → ∀ (z : profileDomain a), 0 ≤ z.val.1 →
      ∀ m, m + 2 < u → ∀ k ≤ n + 1,
      (H D m).jetSeminorm k j z ≤ CH * D ^ (8 * m + 2) / (1 + z.val.1 / D ^ 2) ^ (2 * u + h))
    (hGb : ∀ D : ℝ, 1 ≤ D → ∀ (z : profileDomain a), 0 ≤ z.val.1 →
      ∀ m, m + 2 < u → ∀ k ≤ n,
      (Gb D m).jetSeminorm (k + 1) j z ≤ CG * (1 + z.val.1) ^ m) :
    let O := inwardProfileOperators a P d Λ
    let C := 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + 2 * CG
    ∀ D : ℝ, 1 ≤ D → ∀ (z : profileDomain a), 0 ≤ z.val.1 → ∀ k ≤ n,
      (logCoeff (kappa a) (profileVelocity O (F D) (H D) (Gb D)) u -
        logCoeff (kappa a) (profileVelocity O 0 0 (Gb D)) u).jetSeminorm k j z ≤
        inwardLogBudget u k C * (D ^ (8 * (u - 2)) / (1 + z.val.1) ^ h) +
        inwardLogBudget u k C * (D ^ (8 * (u - 2)) / (1 + z.val.1 / D ^ 2) ^ h) := by
  intro O C D hD z hz k hk
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  obtain ⟨hfast, hslow, hrad⟩ :=
    inwardVelocityFactor_bounds_of_potential_jets P d Λ (F D) (H D) (Gb D) u n j h z hz
      hD hCF hCH hCG (hF D hD z hz) (hH D hD z hz) (hGb D hD z hz)
  exact jetSeminorm_inward_logCoeff_sub_radial_le O (F D) (H D) (Gb D) u k j h z hz hD hC
    (fun i hi r hr ↦ hfast i hi r (hr.trans hk))
    (fun i hi r hr ↦ hslow i hi r (hr.trans hk))
    (fun i hi r hr ↦ hrad i hi r (hr.trans hk))

end

end NLW
