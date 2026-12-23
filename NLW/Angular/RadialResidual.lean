module

public import NLW.Angular.CommonLogIdentity
public import NLW.Angular.RadialLogSubstitution
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Tactic.Ring

/-! # Cancellation of the scalar radial residual

The stationary logarithm recurrence cancels the radial velocity in the inward
residual, with the forcing at order two. The scalar identities hold on the
whole real line.
-/

public section

open Filter Polynomial Set
open scoped ContDiff Topology

namespace NLW

/-- The even coefficient of the radial logarithm in terms of the stationary coefficient. -/
theorem logCoeff_radialProfileVelocity_even_eq_stationary {c : ℕ → ℝ} (hc : c 0 = 1)
    (ℓ κ : ℝ) (n : ℕ) :
    logCoeff κ (radialProfileVelocity c ℓ κ) (2 * n) =
      (ℓ * κ) ^ n * radialStationaryLogCoeff c n := by
  rw [logCoeff_radialProfileVelocity_even c hc ℓ κ (N := n) le_rfl,
    radialStationaryLogCoeff]
  rfl

/-- The slow derivative at even order, expressed using the stationary logarithm coefficient. -/
theorem hasDerivAt_logCoeff_radialProfileVelocity_even_stationary {c : ℕ → ℝ} (hc : c 0 = 1)
    (ℓ κ : ℝ) (n : ℕ) :
    HasDerivAt (fun k => logCoeff k (radialProfileVelocity c ℓ k) (2 * n))
      ((n : ℝ) * radialStationaryLogCoeff c n * ℓ ^ n * κ ^ (n - 1)) κ :=
  hasDerivAt_logCoeff_radialProfileVelocity_even c hc ℓ κ (N := n) le_rfl

/-- At every index the slow derivative is the even-order monomial or zero at odd order. -/
theorem deriv_logCoeff_radialProfileVelocity {c : ℕ → ℝ} (hc : c 0 = 1)
    (ℓ κ : ℝ) (i : ℕ) :
    deriv (fun k => logCoeff k (radialProfileVelocity c ℓ k) i) κ =
      if i % 2 = 0 then
        (↑(i / 2) : ℝ) * radialStationaryLogCoeff c (i / 2) * ℓ ^ (i / 2) * κ ^ (i / 2 - 1)
      else 0 := by
  by_cases he : i % 2 = 0
  · rw [ite_eq_left he, show i = 2 * (i / 2) by omega]
    rw [show 2 * (i / 2) / 2 = i / 2 by omega]
    exact (hasDerivAt_logCoeff_radialProfileVelocity_even_stationary hc ℓ κ (i / 2)).deriv
  · rw [ite_eq_right he, show i = 2 * (i / 2) + 1 by omega]
    exact (hasDerivAt_logCoeff_radialProfileVelocity_odd c ℓ κ (i / 2)).deriv

/-- The radial velocity coefficients are smooth, by the monomial formula at even orders. -/
theorem contDiff_radialProfileVelocity (c : ℕ → ℝ) (ℓ : ℝ) (i : ℕ) :
    ContDiff ℝ ∞ (fun k => radialProfileVelocity c ℓ k i) := by
  by_cases he : i % 2 = 0
  · by_cases hzero : i = 0
    · subst i
      simp_rw [radialProfileVelocity_eq_zero_of_lt_two c ℓ _ (by omega : 0 < 2)]
      exact contDiff_const
    · obtain ⟨n, hn, rfl⟩ : ∃ n, 0 < n ∧ i = 2 * n := ⟨i / 2, by omega, by omega⟩
      simp_rw [radialProfileVelocity_even c ℓ _ hn]
      exact contDiff_const.mul (contDiff_id.pow _)
  · obtain ⟨n, rfl⟩ : ∃ n, i = 2 * n + 1 := ⟨i / 2, by omega⟩
    simp_rw [radialProfileVelocity_odd]
    exact contDiff_const

/-- The radial logarithm coefficients are smooth by the even monomial and odd zero formulas. -/
theorem contDiff_logCoeff_radialProfileVelocity {c : ℕ → ℝ} (hc : c 0 = 1) (ℓ : ℝ) (i : ℕ) :
    ContDiff ℝ ∞ (fun k => logCoeff k (radialProfileVelocity c ℓ k) i) := by
  by_cases he : i % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, i = 2 * n := ⟨i / 2, by omega⟩
    simp_rw [logCoeff_radialProfileVelocity_even_eq_stationary hc]
    exact ((contDiff_const.mul contDiff_id).pow n).mul contDiff_const
  · obtain ⟨n, rfl⟩ : ∃ n, i = 2 * n + 1 := ⟨i / 2, by omega⟩
    simp_rw [logCoeff_radialProfileVelocity_odd]
    exact contDiff_const

/-- For a normalized sequence satisfying the stationary recurrence, the slow derivative
is the radial velocity minus the order-two forcing. -/
theorem hasDerivAt_logCoeff_radialProfileVelocity_of_log_identity {c : ℕ → ℝ}
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (ℓ κ : ℝ) (i : ℕ) :
    HasDerivAt (fun k => logCoeff k (radialProfileVelocity c ℓ k) i)
      (radialProfileVelocity c ℓ κ i - 2 * ℓ * (if i = 2 then 1 else 0)) κ := by
  by_cases he : i % 2 = 0
  · obtain ⟨n, rfl⟩ : ∃ n, i = 2 * n := ⟨i / 2, by omega⟩
    by_cases hzero : n = 0
    · subst n
      simpa only [mul_zero, Nat.cast_zero, zero_mul,
        radialProfileVelocity_eq_zero_of_lt_two c ℓ κ (by omega : 0 < 2),
        ite_eq_right (by omega : (0 : ℕ) ≠ 2), sub_zero] using
        (hasDerivAt_logCoeff_radialProfileVelocity_even_stationary hc ℓ κ 0)
    · have hn : 0 < n := Nat.pos_of_ne_zero hzero
      have hd := hasDerivAt_logCoeff_radialProfileVelocity_even_stationary hc ℓ κ n
      rw [hrec n hn] at hd
      rw [radialProfileVelocity_even c ℓ κ hn]
      by_cases hfirst : n = 1
      · subst n
        convert hd using 1
        simp only [ite_true, Nat.sub_self, pow_zero, pow_one, mul_one]
        ring
      · rw [ite_eq_right (by omega : 2 * n ≠ 2), mul_zero, sub_zero]
        rwa [ite_eq_right hfirst, sub_zero] at hd
  · obtain ⟨n, rfl⟩ : ∃ n, i = 2 * n + 1 := ⟨i / 2, by omega⟩
    rw [radialProfileVelocity_odd, ite_eq_right (by omega : 2 * n + 1 ≠ 2), mul_zero, sub_zero]
    exact hasDerivAt_logCoeff_radialProfileVelocity_odd c ℓ κ n

/-- The pure radial contribution to each scalar inward residual is exactly zero. -/
theorem radialProfile_residual_eq_zero {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (ℓ κ : ℝ) (i : ℕ) :
    deriv (fun k => logCoeff k (radialProfileVelocity c ℓ k) i) κ -
      radialProfileVelocity c ℓ κ i + 2 * ℓ * (if i = 2 then 1 else 0) = 0 := by
  rw [(hasDerivAt_logCoeff_radialProfileVelocity_of_log_identity hc hrec ℓ κ i).deriv]
  ring

/-- The common coefficients give the quantitative radial Taylor estimates and the
exact scalar profile cancellation at every order. -/
theorem exists_common_radial_series_with_residual_eq_zero :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧ c 1 = 2 ∧
      (∀ m j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ ℓ k₀ : ℝ, 0 < ℓ → 0 < k₀ →
          ∀ᶠ ε : ℝ in 𝓝[>] 0,
            let L := ε ^ 2 * ℓ
            ∀ α : ℝ, 0 < α → α < 1 / 2 →
              |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 →
              |Real.log (1 / (α * L)) - 1 / ε| ≤ α →
              ∀ v : ℝ → ℝ, ContDiff ℝ ∞ v →
                (∀ t : ℝ, 0 < t →
                  DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
                    ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
                      2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) →
                (∀ t : ℝ, 0 < t →
                  (1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) →
                ∀ κ ∈ Icc k₀ (8 * radialCut ε),
                  let f := fun k => k * radialRatio α L v (radialXi α L k) -
                    radialTaylorValue c j (L * k)
                  |radialLogDeriv m f κ| ≤ C * (L * κ) ^ (j + 1) ∧
                    |f κ| ≤ C * (L * κ) ^ (j + 1)) ∧
      ∀ (ℓ κ : ℝ) (i : ℕ),
        deriv (fun k => logCoeff k (radialProfileVelocity c ℓ k) i) κ -
          radialProfileVelocity c ℓ κ i + 2 * ℓ * (if i = 2 then 1 else 0) = 0 := by
  obtain ⟨c, hc₀, hc₁, hest, hrec⟩ := exists_common_radial_series_with_log_identity
  exact ⟨c, hc₀, hc₁, hest, radialProfile_residual_eq_zero hc₀ hrec⟩

end NLW
