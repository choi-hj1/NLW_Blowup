module

public import NLW.Angular.InwardHistoryResidual
public import NLW.Angular.InwardVaryInduction
public import NLW.Angular.LayerResidualTaylor

import NLW.Angular.InwardHistoryDefect
import NLW.Angular.InwardResidualHeat
import NLW.Angular.JetMultipliers
import NLW.Angular.JetProducts
import NLW.Angular.ProfileLinearBounds
import NLW.Angular.HeatCausality
import NLW.Angular.PrincipalSuccessor
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The flat residual of truncated inward packet profiles

The geometric reciprocal gives a finite polynomial with the same low coefficients
as the flat equation. Its exact remainder has one higher power of the velocity
perturbation for each retained geometric term.

For histories with varying starts, the numerator and velocity coefficients
have uniform bounds in slow derivatives and lattice weights.
-/

public section

open Finset Polynomial Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

noncomputable section

private theorem geometric_defect_identity {A : Type*} [CommRing A]
    (N : ℕ) (hN : 1 ≤ N) (u : A) :
    (1 + u) * (∑ l ∈ Finset.Ico 2 (N + 1), (-1) ^ l * u ^ (l - 1)) =
      u + (-1) ^ N * u ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k.succ.succ + 1 = (k.succ + 1) + 1 by omega,
      sum_Ico_succ_top (by omega), mul_add, ih (by omega)]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ _ (k + 1), pow_succ _ k]
    ring

/-- Evaluation of the unrewritten flat residual multiplied by `ε²`. The velocity
is the radial background plus the actual shifted derivatives of the finite
potential. The reciprocal is evaluated exactly. -/
@[expose] def inwardScaledFlatResidual {A : Type*} [CommRing A] [Algebra ℚ A]
    (N : ℕ) (O : ProfileOperators A) (κ b ℓ : A) (F H Gb : ℕ → A)
    (φ : A →+* ℂ) (ε : ℝ) : ℂ :=
  let E := layerPolynomialEval φ ε
  let r := profileVelocityPolynomial N O F H Gb
  E (flatLinearPolynomial N O F H Gb + X ^ 4 * C (2 * ℓ)) +
    (φ κ - (φ b + E r)⁻¹) *
      E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r)

/-- The exact reciprocal error after evaluation of the geometric polynomial.
The last factor is `ε²` times the total radial derivative of the velocity. -/
theorem inwardScaledFlatResidual_sub_geometric {A : Type*} [CommRing A] [Algebra ℚ A]
    {N : ℕ} (hN : 1 ≤ N) (O : ProfileOperators A) (κ b ℓ : A) (F H Gb : ℕ → A)
    (φ : A →+* ℂ) (ε : ℝ) (hb : κ * b = 1) :
    let E := layerPolynomialEval φ ε
    let r := profileVelocityPolynomial N O F H Gb
    let u := φ κ * E r
    1 + u ≠ 0 →
      inwardScaledFlatResidual N O κ b ℓ F H Gb φ ε -
          E (flatRationalResidualPolynomial N O κ b ℓ F H Gb) =
        -(φ κ * ((-1 : ℂ) ^ N * u ^ N) / (1 + u)) *
          E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r) := by
  intro E r u hu
  have hκb : φ κ * φ b = 1 := by rw [← map_mul, hb, map_one]
  have hκ : φ κ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hκb
    exact zero_ne_one hκb
  have hvelocity : φ b + E r = (1 + u) / φ κ := by
    apply (eq_div_iff hκ).2
    dsimp only [u]
    calc
      _ = φ κ * φ b + φ κ * E r := by ring
      _ = _ := by rw [hκb]
  have hC : E (C κ) = φ κ := eval₂_C φ (ε : ℂ)
  have hg : (1 + u) * E (profileReciprocalDefect N (C κ * r)) =
      u + (-1) ^ N * u ^ N := by
    rw [profileReciprocalDefect, map_sum]
    simp only [map_mul, map_pow, map_neg, map_one]
    rw [hC]
    exact geometric_defect_identity N hN u
  have hc : φ κ - (φ b + E r)⁻¹ - φ κ * E (profileReciprocalDefect N (C κ * r)) =
      -(φ κ * ((-1 : ℂ) ^ N * u ^ N) / (1 + u)) := by
    rw [hvelocity, inv_div, ← neg_div, eq_div_iff hu, sub_mul, sub_mul, div_mul_cancel₀ _ hu]
    linear_combination -φ κ * hg
  change E (flatLinearPolynomial N O F H Gb + X ^ 4 * C (2 * ℓ)) +
      (φ κ - (φ b + E r)⁻¹) *
        E (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r) -
      E (flatLinearPolynomial N O F H Gb +
        C κ * profileReciprocalDefect N (C κ * r) *
          (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r) +
        X ^ 4 * C (2 * ℓ)) = _
  simp only [map_add, map_mul, hC, ← hc]
  ring

/-- No negative-order terms survive clearing the two inverse powers in the flat
equation. The velocity starts at order one, so the geometric defect does too. -/
theorem coeff_flatRationalResidualPolynomial_eq_zero_of_lt_two {A : Type*}
    [CommRing A] [Algebra ℚ A]
    (N : ℕ) (O : ProfileOperators A) (κ b ℓ : A) (F H Gb : ℕ → A) {j : ℕ}
    (hj : j < 2) :
    (flatRationalResidualPolynomial N O κ b ℓ F H Gb).coeff j = 0 := by
  have hr : (profileVelocityPolynomial N O F H Gb).coeff 0 = 0 := by
    simp [profileVelocityPolynomial]
  have hS : (profileReciprocalDefect N (C κ * profileVelocityPolynomial N O F H Gb)).coeff 0 = 0 := by
    rw [profileReciprocalDefect, finsetSum_coeff]
    apply sum_eq_zero
    intro l hl
    have hl' : 0 < l - 1 := by have := (mem_Ico.mp hl).1; omega
    have hpow : ((C κ * profileVelocityPolynomial N O F H Gb) ^ (l - 1)).coeff 0 = 0 := by
      rw [coeff_profile_pow, cauchyPowCoeff_eq_zero_of_lt _ hl']
      rw [coeff_C_mul, hr, mul_zero]
    rw [mul_coeff_zero, hpow, mul_zero]
  have hL (K Y : A →ₗ[ℚ] A) (p : A[X]) {j : ℕ} (hj : j < 2)
      (hp : ∀ s < 2, p.coeff s = 0) :
      (profileChartDerivative K Y p).coeff j = 0 := by
    cases j with
    | zero => simp [profileChartDerivative, coeff_profilePolyMap, hp]
    | succ j =>
      have hj : j = 0 := by omega
      subst j
      simp [profileChartDerivative, coeff_profilePolyMap, hp]
  have hV : ∀ j < 2, (X ^ 2 * profilePolynomial N (profilePotential F H Gb)).coeff j = 0 := by
    intro j hj
    rw [coeff_X_pow_mul', ite_eq_right (by omega)]
  have hlin (j : ℕ) (hj : j < 2) :
      (flatLinearPolynomial N O F H Gb).coeff j = 0 := by
    simp only [flatLinearPolynomial, coeff_add, coeff_C_mul, hL _ _ _ hj
      (fun s hs ↦ hL O.angle₁ O.space₁ _ hs hV), hL _ _ _ hj
      (fun s hs ↦ hL O.angle₂ O.space₂ _ hs hV), mul_zero, add_zero]
    cases j with
    | zero => exact coeff_X_mul_zero _
    | succ j =>
      have hj : j = 0 := by omega
      subst j
      rw [coeff_X_mul, coeff_profilePolyMap, hr, map_zero]
  have hp (j : ℕ) (hj : j < 2) :
      (C κ * profileReciprocalDefect N (C κ * profileVelocityPolynomial N O F H Gb) *
        (X ^ 2 * (profilePolyMap O.slow (profileVelocityPolynomial N O F H Gb) - C (b ^ 2)) +
          X * profilePolyMap O.fast (profileVelocityPolynomial N O F H Gb))).coeff j = 0 := by
    have hleft : (C κ * profileReciprocalDefect N
        (C κ * profileVelocityPolynomial N O F H Gb)).coeff 0 = 0 := by
      rw [coeff_C_mul, hS, mul_zero]
    rw [coeff_mul]
    refine sum_eq_zero fun ij hij ↦ ?_
    have hij := Finset.mem_antidiagonal.mp hij
    by_cases h₀ : ij.1 = 0
    · rw [h₀, hleft, zero_mul]
    · have h₁ : ij.2 = 0 := by omega
      rw [h₁, coeff_add, coeff_X_pow_mul', coeff_X_mul_zero]
      simp
  simp only [flatRationalResidualPolynomial, coeff_add, hlin j hj, hp j hj, zero_add,
    coeff_X_pow_mul', ite_eq_right (show ¬ 4 ≤ j by omega)]

/-- The polynomial numerator of the flat residual after multiplication by
both `ε²` and the normalized velocity. The radial background cancels out
of this numerator. -/
@[expose] def inwardFlatNumerator {A : Type*} [CommRing A] [Algebra ℚ A]
    (N : ℕ) (O : ProfileOperators A) (κ ℓ : A) (F H Gb : ℕ → A) : A[X] :=
  let r := profileVelocityPolynomial N O F H Gb
  let u := C κ * r
  (1 + u) * (flatLinearPolynomial N O F H Gb + X ^ 4 * C (2 * ℓ)) +
    C κ * u * (X ^ 2 * profilePolyMap O.slow r + X * profilePolyMap O.fast r) -
    X ^ 2 * r

/-- The polynomial numerator gives the exact scaled flat residual at every
evaluation point where the normalized velocity is nonzero. -/
theorem inwardScaledFlatResidual_eq_div_numerator {A : Type*} [CommRing A] [Algebra ℚ A]
    (N : ℕ) (O : ProfileOperators A) (κ b ℓ : A) (F H Gb : ℕ → A)
    (φ : A →+* ℂ) (ε : ℝ) (hb : κ * b = 1) :
    let E := layerPolynomialEval φ ε
    1 + φ κ * E (profileVelocityPolynomial N O F H Gb) ≠ 0 →
      inwardScaledFlatResidual N O κ b ℓ F H Gb φ ε =
        E (inwardFlatNumerator N O κ ℓ F H Gb) /
          (1 + φ κ * E (profileVelocityPolynomial N O F H Gb)) := by
  intro E hu
  let r := profileVelocityPolynomial N O F H Gb
  have hκb : φ κ * φ b = 1 := by rw [← map_mul, hb, map_one]
  have hκ : φ κ ≠ 0 := by
    intro h
    rw [h, zero_mul] at hκb
    exact zero_ne_one hκb
  have hvelocity : φ b + E r = (1 + φ κ * E r) / φ κ := by
    apply (eq_div_iff hκ).2
    linear_combination hκb
  have hC (x : A) : E (C x) = φ x := eval₂_C φ (ε : ℂ)
  have hcancel : φ κ ^ 2 * φ b ^ 2 = 1 := by rw [← mul_pow, hκb, one_pow]
  apply (eq_div_iff hu).2
  unfold inwardScaledFlatResidual inwardFlatNumerator
  change (E _ + (φ κ - (φ b + E r)⁻¹) * E _) * (1 + φ κ * E r) = E _
  rw [hvelocity, inv_div]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, hC]
  rw [add_mul, mul_right_comm (φ κ - φ κ / (1 + φ κ * E r)), sub_mul,
    div_mul_cancel₀ _ hu]
  linear_combination -(E (X : A[X])) ^ 2 * E r * hcancel

private theorem coeff_mul_eq_of_agree {A : Type*} [Semiring A] (p q q' : A[X]) (j : ℕ)
    (h : ∀ i ≤ j, q.coeff i = q'.coeff i) :
    (p * q).coeff j = (p * q').coeff j := by
  simp only [coeff_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij := Finset.mem_antidiagonal.mp hij
  rw [h ij.2 (by omega)]

private theorem coeff_mul_eq_zero_of_add_lt {A : Type*} [Semiring A]
    (p q : A[X]) {m n j : ℕ} (hj : j < m + n)
    (hp : ∀ i < m, p.coeff i = 0) (hq : ∀ i < n, q.coeff i = 0) :
    (p * q).coeff j = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun ij hij ↦ ?_
  have hij := Finset.mem_antidiagonal.mp hij
  by_cases h : ij.1 < m
  · rw [hp _ h, zero_mul]
  · rw [hq _ (by omega), mul_zero]

/-- Up through degree `N+1`, the exact numerator has the same coefficients
as the geometric residual multiplied by the normalized velocity. -/
theorem coeff_inwardFlatNumerator_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    {N j : ℕ} (hN : 1 ≤ N) (hj : j < N + 2)
    (O : ProfileOperators A) (κ b ℓ : A) (F H Gb : ℕ → A) (hb : κ * b = 1) :
    let u := C κ * profileVelocityPolynomial N O F H Gb
    (inwardFlatNumerator N O κ ℓ F H Gb).coeff j =
      ((1 + u) * flatRationalResidualPolynomial N O κ b ℓ F H Gb).coeff j := by
  intro u
  let r := profileVelocityPolynomial N O F H Gb
  let W := X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r
  have hg : (1 + u) * profileReciprocalDefect N u = u + (-1) ^ N * u ^ N :=
    geometric_defect_identity N hN u
  have hc : C κ * C b = (1 : A[X]) := by rw [← C_mul, hb, map_one]
  have hcancel : C κ ^ 2 * C b ^ 2 = (1 : A[X]) := by rw [← mul_pow, hc, one_pow]
  have he : (1 + u) * flatRationalResidualPolynomial N O κ b ℓ F H Gb =
      inwardFlatNumerator N O κ ℓ F H Gb + C κ * ((-1) ^ N * u ^ N) * W := by
    change (1 + u) * (flatLinearPolynomial N O F H Gb +
      C κ * profileReciprocalDefect N u * W + X ^ 4 * C (2 * ℓ)) = _
    have he' : (1 + u) * (C κ * profileReciprocalDefect N u * W) =
        C κ * (u + (-1) ^ N * u ^ N) * W := by
      linear_combination (C κ * W) * hg
    rw [mul_add, mul_add, he']
    dsimp only [inwardFlatNumerator, W, u, r]
    rw [map_pow]
    linear_combination -X ^ 2 * profileVelocityPolynomial N O F H Gb * hcancel
  have hr : r.coeff 0 = 0 := by simp [r, profileVelocityPolynomial]
  have hu : u.coeff 0 = 0 := by
    change (C κ * r).coeff 0 = 0
    rw [coeff_C_mul, hr, mul_zero]
  have hW (j : ℕ) (hj : j < 2) : W.coeff j = 0 := by
    change (X ^ 2 * (profilePolyMap O.slow r - C (b ^ 2)) + X * profilePolyMap O.fast r).coeff j = 0
    rw [coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), zero_add]
    cases j with
    | zero => exact coeff_X_mul_zero _
    | succ j =>
      have hj : j = 0 := by omega
      subst j
      rw [coeff_X_mul, coeff_profilePolyMap, hr, map_zero]
  have hprod : (C κ * ((-1) ^ N * u ^ N) * W).coeff j = 0 := by
    apply coeff_mul_eq_zero_of_add_lt _ _ hj (hq := hW)
    intro i hi
    have hsign : ((-1 : A[X]) ^ N) = C ((-1 : A) ^ N) := by simp
    rw [coeff_C_mul, hsign, coeff_C_mul, coeff_profile_pow,
      cauchyPowCoeff_eq_zero_of_lt hu hi, mul_zero, mul_zero]
  rw [he, coeff_add, hprod, add_zero]

private theorem norm_inward_reconstruct_le {a : ℝ} (z : profileDomain a)
    (d : ℕ) (θ : ℝ × ℝ) (x : ℝ) (f : SlowProfile a) :
    ‖layerProfileReconstruct z d θ x f‖ ≤ f.jetSeminorm 0 0 z := by
  rw [layerProfileReconstruct_apply, jetSeminorm_zero_order]
  change ‖∑' q, f z q * latticeChar d θ x q‖ ≤
    ∑' q, latticeWeight q ^ 0 * ‖f z q‖
  simp only [pow_zero, one_mul]
  simpa only [norm_mul, norm_lattice_char, mul_one] using
    (norm_tsum_le_tsum_norm (f := fun q ↦ f z q * latticeChar d θ x q)
      (by simpa only [norm_mul, norm_lattice_char, mul_one, pow_zero, one_mul] using (f z).summable_weightedMass 0))

/-- A finite polynomial whose coefficients below `m` vanish can be evaluated
using coefficient bounds on a growing scale `W`. The factor `(ε W)^m`
records the first surviving degree. -/
theorem norm_layerPolynomialEval_le_of_scaled_coeff {A : Type*} [CommRing A]
    (φ : A →+* ℂ) (p : A[X]) {m L : ℕ} {ε W B : ℝ}
    (hε : 0 ≤ ε) (hW : 0 ≤ W) (hsmall : ε * W ≤ 1) (hB : 0 ≤ B)
    (hlow : ∀ j < m, p.coeff j = 0) (hhigh : ∀ j ≥ L, p.coeff j = 0)
    (hcoeff : ∀ j < L, ‖φ (p.coeff j)‖ ≤ B * W ^ j) :
    ‖layerPolynomialEval φ ε p‖ ≤ (L : ℝ) * B * (ε * W) ^ m := by
  have hp : profilePolynomial L p.coeff = p := by
    ext j
    rw [coeff_profilePolynomial]
    by_cases hj : j < L
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj, hhigh j (le_of_not_gt hj)]
  have he : layerPolynomialEval φ ε p =
      ∑ j ∈ range L, φ (p.coeff j) * (ε : ℂ) ^ j := by
    conv_lhs => rw [← hp]
    simp only [profilePolynomial, map_sum, layerPolynomialEval, coe_eval₂RingHom, eval₂_monomial]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ range L, B * (ε * W) ^ m := by
      refine sum_le_sum fun j hj ↦ ?_
      by_cases h : j < m
      · rw [hlow j h, map_zero, zero_mul, norm_zero]
        positivity
      · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε]
        calc
          _ ≤ (B * W ^ j) * ε ^ j :=
            mul_le_mul_of_nonneg_right (hcoeff j (mem_range.mp hj)) (pow_nonneg hε _)
          _ = B * (ε * W) ^ j := by rw [mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (mul_nonneg hε hW) hsmall (le_of_not_gt h)) hB
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_assoc]

/-- Coefficient bounds in slow jets and lattice weights, with a uniform finite
cutoff. The extra exponent accounts for factors such as the slow coordinate. -/
private def InwardPolyBudget {ι : Type*} (a : ι → ℝ)
    (W : ∀ i, profileDomain (a i) → ℝ) (e : ℕ) (p : ∀ i, (SlowProfile (a i))[X]) : Prop :=
  (∃ L : ℕ, ∀ i j, L ≤ j → (p i).coeff j = 0) ∧
  ∀ n k : ℕ, ∃ B ≥ (0 : ℝ), ∀ i j (z : profileDomain (a i)), ∀ l ≤ n, ∀ w ≤ k,
    ((p i).coeff j).jetSeminorm l w z ≤ B * W i z ^ (j + e)

namespace InwardPolyBudget

variable {ι : Type*} {a : ι → ℝ} {W : ∀ i, profileDomain (a i) → ℝ}
variable {e f : ℕ} {p q : ∀ i, (SlowProfile (a i))[X]}

private theorem weaken (hp : InwardPolyBudget a W e p) (hef : e ≤ f)
    (hW : ∀ i z, 1 ≤ W i z) : InwardPolyBudget a W f p := by
  refine ⟨hp.1, fun n k ↦ ?_⟩
  obtain ⟨B, hB, hp⟩ := hp.2 n k
  refine ⟨B, hB, fun i j z l hl w hw ↦ (hp i j z l hl w hw).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hW i z) (Nat.add_le_add_left hef j)) hB

private theorem add (hp : InwardPolyBudget a W e p) (hq : InwardPolyBudget a W e q) :
    InwardPolyBudget a W e (fun i ↦ p i + q i) := by
  obtain ⟨L, hL⟩ := hp.1
  obtain ⟨K, hK⟩ := hq.1
  refine ⟨⟨max L K, fun i j hj ↦ ?_⟩, fun n k ↦ ?_⟩
  · rw [coeff_add, hL i j ((le_max_left _ _).trans hj),
      hK i j ((le_max_right _ _).trans hj), add_zero]
  · obtain ⟨B, hB, hp⟩ := hp.2 n k
    obtain ⟨C, hC, hq⟩ := hq.2 n k
    refine ⟨B + C, add_nonneg hB hC, fun i j z l hl w hw ↦ ?_⟩
    rw [coeff_add, add_mul]
    exact (jetSeminorm_add_le _ _ _ _ _).trans
      (add_le_add (hp i j z l hl w hw) (hq i j z l hl w hw))

private theorem neg (hp : InwardPolyBudget a W e p) :
    InwardPolyBudget a W e (fun i ↦ -p i) := by
  obtain ⟨L, hL⟩ := hp.1
  refine ⟨⟨L, fun i j hj ↦ by rw [coeff_neg, hL i j hj, neg_zero]⟩, fun n k ↦ ?_⟩
  obtain ⟨B, hB, hp⟩ := hp.2 n k
  refine ⟨B, hB, fun i j z l hl w hw ↦ ?_⟩
  rw [coeff_neg, ← neg_one_smul ℚ, jetSeminorm_rat_smul]
  simpa using hp i j z l hl w hw

private theorem mul (hp : InwardPolyBudget a W e p) (hq : InwardPolyBudget a W f q)
    (hW : ∀ i z, 1 ≤ W i z) :
    InwardPolyBudget a W (e + f) (fun i ↦ p i * q i) := by
  obtain ⟨L, hL⟩ := hp.1
  obtain ⟨K, hK⟩ := hq.1
  have htail (i : ι) (j : ℕ) (hj : L + K ≤ j) : (p i * q i).coeff j = 0 := by
    rw [coeff_mul]
    refine sum_eq_zero fun ij hij ↦ ?_
    have hij := Finset.mem_antidiagonal.mp hij
    by_cases h : L ≤ ij.1
    · rw [hL i _ h, zero_mul]
    · rw [hK i _ (by omega), mul_zero]
  refine ⟨⟨L + K, htail⟩, fun n k ↦ ?_⟩
  obtain ⟨B, hB, hp⟩ := hp.2 n k
  obtain ⟨C, hC, hq⟩ := hq.2 n k
  refine ⟨(L + K : ℕ) * ((2 : ℝ) ^ n * (B * C)), by positivity, ?_⟩
  intro i j z l hl w hw
  have hW₀ : 0 ≤ W i z := zero_le_one.trans (hW i z)
  by_cases hj : L + K ≤ j
  · rw [htail i j hj, jetSeminorm_zero]
    positivity
  rw [coeff_mul]
  refine (jetSeminorm_sum_le _ _ _ _ _).trans ?_
  calc
    _ ≤ ∑ ij ∈ Finset.antidiagonal j, ((2 : ℝ) ^ n * (B * C)) * W i z ^ (j + (e + f)) := by
      refine sum_le_sum fun ij hij ↦ ?_
      have hij := Finset.mem_antidiagonal.mp hij
      refine (jetSeminorm_mul_le_of_le _ _ _ _ _
        (fun v hv ↦ hp i ij.1 z v (hv.trans hl) w hw)
        (fun v hv ↦ hq i ij.2 z v (hv.trans hl) w hw)).trans ?_
      calc
        _ ≤ (2 : ℝ) ^ n * ((B * W i z ^ (ij.1 + e)) * (C * W i z ^ (ij.2 + f))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hl) (by positivity)
        _ = _ := by
          rw [show j + (e + f) = (ij.1 + e) + (ij.2 + f) by omega, pow_add]
          ring
    _ ≤ _ := by
      rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show j + 1 ≤ L + K by omega)) (by positivity)) (by positivity)

private theorem map (hp : InwardPolyBudget a W e p)
    (D : ∀ i, SlowProfile (a i) →ₗ[ℚ] SlowProfile (a i))
    (dn dk : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hD : ∀ i u n k z, (D i u).jetSeminorm n k z ≤ C * u.jetSeminorm (n + dn) (k + dk) z) :
    InwardPolyBudget a W e (fun i ↦ profilePolyMap (D i) (p i)) := by
  obtain ⟨L, hL⟩ := hp.1
  refine ⟨⟨L, fun i j hj ↦ by rw [coeff_profilePolyMap, hL i j hj, map_zero]⟩, fun n k ↦ ?_⟩
  obtain ⟨B, hB, hp⟩ := hp.2 (n + dn) (k + dk)
  refine ⟨C * B, mul_nonneg hC hB, fun i j z l hl w hw ↦ ?_⟩
  rw [coeff_profilePolyMap, mul_assoc]
  exact (hD i _ l w z).trans (mul_le_mul_of_nonneg_left
    (hp i j z _ (Nat.add_le_add_right hl _) _ (Nat.add_le_add_right hw _)) hC)

private theorem of_series (K : ℕ) (g : ∀ i, ℕ → SlowProfile (a i))
    (hg : ∀ n k : ℕ, ∃ B ≥ (0 : ℝ), ∀ i j, j < K → ∀ (z : profileDomain (a i)),
      ∀ l ≤ n, ∀ w ≤ k, (g i j).jetSeminorm l w z ≤ B * W i z ^ (j + e))
    (hW : ∀ i z, 1 ≤ W i z) : InwardPolyBudget a W e (fun i ↦ profilePolynomial K (g i)) := by
  refine ⟨⟨K, fun i j hj ↦ by rw [coeff_profilePolynomial, ite_eq_right (not_lt.mpr hj)]⟩,
    fun n k ↦ ?_⟩
  obtain ⟨B, hB, hb⟩ := hg n k
  refine ⟨B, hB, fun i j z l hl w hw ↦ ?_⟩
  have hW₀ := zero_le_one.trans (hW i z)
  rw [coeff_profilePolynomial]
  split
  · exact hb i j ‹j < K› z l hl w hw
  · rw [jetSeminorm_zero]
    positivity

private theorem const (g : ∀ i, SlowProfile (a i))
    (hg : ∀ n k : ℕ, ∃ B ≥ (0 : ℝ), ∀ i (z : profileDomain (a i)), ∀ l ≤ n, ∀ w ≤ k,
      (g i).jetSeminorm l w z ≤ B * W i z ^ e)
    (hW : ∀ i z, 1 ≤ W i z) : InwardPolyBudget a W e (fun i ↦ C (g i)) := by
  have he (i : ι) : profilePolynomial 1 (fun _ ↦ g i) = C (g i) := by
    rw [profilePolynomial, sum_range_one, monomial_zero_left]
  simp_rw [← he]
  apply of_series 1 _ _ hW
  intro n k
  obtain ⟨B, hB, hg⟩ := hg n k
  refine ⟨B, hB, fun i j hj z l hl w hw ↦ ?_⟩
  have hj : j = 0 := by omega
  simpa only [hj, Nat.zero_add] using hg i z l hl w hw

private theorem shift (hp : InwardPolyBudget a W e p) (m : ℕ)
    (hW : ∀ i z, 1 ≤ W i z) :
    InwardPolyBudget a W e (fun i ↦ X ^ m * p i) := by
  obtain ⟨L, hL⟩ := hp.1
  refine ⟨⟨L + m, fun i j hj ↦ ?_⟩, fun n k ↦ ?_⟩
  · rw [coeff_X_pow_mul', ite_eq_left (by omega), hL i _ (by omega)]
  · obtain ⟨B, hB, hp⟩ := hp.2 n k
    refine ⟨B, hB, fun i j z l hl w hw ↦ ?_⟩
    have hW₀ := zero_le_one.trans (hW i z)
    rw [coeff_X_pow_mul']
    split
    · exact (hp i _ z l hl w hw).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (hW i z) (by omega)) hB)
    · rw [jetSeminorm_zero]
      positivity

private theorem rat (hW : ∀ i z, 1 ≤ W i z) (q : ℚ) :
    InwardPolyBudget a W 0 (fun i ↦ C (algebraMap ℚ (SlowProfile (a i)) q)) := by
  apply const _ _ hW
  intro n k
  refine ⟨‖(q : ℂ)‖, norm_nonneg _, fun i z l hl w hw ↦ ?_⟩
  rw [show algebraMap ℚ (SlowProfile (a i)) q = q • (1 : SlowProfile (a i)) by
    rw [Algebra.smul_def, mul_one], jetSeminorm_rat_smul, pow_zero, mul_one]
  apply mul_le_of_le_one_right (norm_nonneg _)
  cases l with
  | zero => rw [jetSeminorm_one_zero]
  | succ l => rw [jetSeminorm_one_of_ne _ _ _ (Nat.succ_ne_zero _)]
              exact zero_le_one

private theorem coordinate (hW : ∀ i z, 1 ≤ W i z)
    (ht : ∀ i (z : profileDomain (a i)), 0 ≤ z.val.1) (htW : ∀ i z, 1 + z.val.1 ≤ W i z) :
    InwardPolyBudget a W 1 (fun i ↦ C (kappa (a i))) := by
  apply const _ _ hW
  exact fun n k ↦ ⟨1, zero_le_one, fun i z l hl w hw ↦ by
    rw [one_mul, pow_one]
    exact (jetSeminorm_kappa_le l w z (ht i z)).trans (htW i z)⟩

private theorem eval_bound (hp : InwardPolyBudget a W e p) (m : ℕ)
    (hlow : ∀ i j, j < m → (p i).coeff j = 0) (d : ℕ) (hW : ∀ i z, 1 ≤ W i z) :
    ∃ B ≥ (0 : ℝ), ∀ i (z : profileDomain (a i)) (θ : ℝ × ℝ) (x ε : ℝ),
      0 ≤ ε → ε * W i z ≤ 1 →
      ‖layerPolynomialEval (layerProfileReconstruct z d θ x) ε (p i)‖ ≤
        B * W i z ^ e * (ε * W i z) ^ m := by
  obtain ⟨L, hL⟩ := hp.1
  obtain ⟨B, hB, h⟩ := hp.2 0 0
  refine ⟨(L : ℝ) * B, by positivity, fun i z θ x ε hε hs ↦ ?_⟩
  have hW₀ := zero_le_one.trans (hW i z)
  rw [mul_assoc (L : ℝ) B]
  apply norm_layerPolynomialEval_le_of_scaled_coeff _ _ hε hW₀ hs (by positivity)
    (hlow i) (hL i)
  intro j hj
  refine (norm_inward_reconstruct_le z d θ x _).trans ?_
  rw [mul_assoc, ← pow_add, add_comm e j]
  exact h i j z 0 le_rfl 0 le_rfl

private theorem eval_tail_bound (hp : InwardPolyBudget a W e p)
    (d : ℕ) (hW : ∀ i z, 1 ≤ W i z) :
    ∃ B ≥ (0 : ℝ), ∀ i m (z : profileDomain (a i)) (θ : ℝ × ℝ) (x ε : ℝ),
      0 ≤ ε → ε * W i z ≤ 1 →
      ‖layerPolynomialEval (layerProfileReconstruct z d θ x) ε
          (p i - profilePolynomial m (p i).coeff)‖ ≤ B * W i z ^ e * (ε * W i z) ^ m := by
  obtain ⟨L, hL⟩ := hp.1
  obtain ⟨B, hB, h⟩ := hp.2 0 0
  refine ⟨(L : ℝ) * B, by positivity, fun i m z θ x ε hε hs ↦ ?_⟩
  have hW₀ := zero_le_one.trans (hW i z)
  rw [mul_assoc (L : ℝ) B]
  apply norm_layerPolynomialEval_le_of_scaled_coeff _ _ hε hW₀ hs (by positivity)
  · intro j hj
    rw [coeff_sub, coeff_profilePolynomial, ite_eq_left hj, sub_self]
  · intro j hj
    rw [coeff_sub, coeff_profilePolynomial, hL i j hj]
    split <;> simp
  · intro j hj
    rw [coeff_sub, coeff_profilePolynomial]
    by_cases hjm : j < m
    · rw [ite_eq_left hjm, sub_self, map_zero, norm_zero]
      positivity
    · rw [ite_eq_right hjm, sub_zero]
      refine (norm_inward_reconstruct_le z d θ x _).trans ?_
      rw [mul_assoc, ← pow_add, add_comm e j]
      exact h i j z 0 le_rfl 0 le_rfl

end InwardPolyBudget

private theorem profilePolynomial_add {A : Type*} [CommRing A] [Algebra ℚ A]
    (N : ℕ) (f g : ℕ → A) :
    profilePolynomial N (fun j ↦ f j + g j) =
      profilePolynomial N f + profilePolynomial N g := by
  ext j
  simp only [coeff_profilePolynomial, coeff_add]
  split <;> simp

private theorem inward_numerator_uniform_budgets {ι : Type*} {a : ι → ℝ}
    {W : ∀ i, profileDomain (a i) → ℝ} (P d Λ N : ℕ) (ℓ : ℝ)
    (F H Gb : ∀ i, ℕ → SlowProfile (a i))
    (hW : ∀ i z, 1 ≤ W i z) (ht : ∀ i (z : profileDomain (a i)), 0 ≤ z.val.1)
    (htW : ∀ i z, 1 + z.val.1 ≤ W i z)
    (hF : InwardPolyBudget a W 1 (fun i ↦ profilePolynomial N (F i)))
    (hH : InwardPolyBudget a W 1 (fun i ↦ profilePolynomial N (H i)))
    (hGb : InwardPolyBudget a W 1 (fun i ↦ profilePolynomial N (Gb i))) :
    let O := fun i ↦ inwardProfileOperators (a i) P d Λ
    (InwardPolyBudget a W 2 (fun i ↦ C (kappa (a i)) *
      profileVelocityPolynomial N (O i) (F i) (H i) (Gb i))) ∧
    InwardPolyBudget a W 4 (fun i ↦ inwardFlatNumerator N (O i) (kappa (a i))
      (ell (a i) ℓ) (F i) (H i) (Gb i)) := by
  intro O
  let V := fun i ↦ profilePolynomial N (profilePotential (F i) (H i) (Gb i))
  have hV : InwardPolyBudget a W 1 V := by
    have he (i : ι) : V i = profilePolynomial N (Gb i) +
        profilePolynomial N (H i) + profilePolynomial N (F i) := by
      change profilePolynomial N (fun j ↦ (Gb i j + H i j) + F i j) = _
      rw [profilePolynomial_add, profilePolynomial_add]
    rw [funext he]
    exact (hGb.add hH).add hF
  have hs {e : ℕ} {p : ∀ i, (SlowProfile (a i))[X]} (h : InwardPolyBudget a W e p) :
      InwardPolyBudget a W e (fun i ↦ profilePolyMap (O i).slow (p i)) :=
    h.map _ 1 0 1 zero_le_one (fun i u n k z ↦ by
      simpa only [O, inwardProfileOperators, Derivation.coeFn_coe, Nat.add_zero, one_mul] using jetSeminorm_kappaDerivation_le u n k z)
  have hx {e : ℕ} {p : ∀ i, (SlowProfile (a i))[X]} (h : InwardPolyBudget a W e p) :
      InwardPolyBudget a W e (fun i ↦ profilePolyMap (O i).fast (p i)) :=
    h.map _ 0 1 _ (abs_nonneg ((d : ℝ)⁻¹)) (fun i u n k z ↦ by
      simpa only [O, inwardProfileOperators, Derivation.coeFn_coe, Nat.add_zero] using jetSeminorm_fastAxialDerivation_le d u n k z)
  have htime {e : ℕ} {p : ∀ i, (SlowProfile (a i))[X]} (h : InwardPolyBudget a W e p) :
      InwardPolyBudget a W e (fun i ↦ profilePolyMap (O i).time (p i)) :=
    h.map _ 0 1 _ (abs_nonneg ((P : ℝ)⁻¹)) (fun i u n k z ↦ by
      simpa only [O, inwardProfileOperators, Derivation.coeFn_coe, Nat.add_zero] using jetSeminorm_fastTemporalDerivation_le P u n k z)
  have hc₁ {e : ℕ} {p : ∀ i, (SlowProfile (a i))[X]} (h : InwardPolyBudget a W e p) :
      InwardPolyBudget a W e (fun i ↦ profileChartDerivative (O i).angle₁ (O i).space₁ (p i)) := by
    have hA := h.map (fun i ↦ (O i).angle₁) 0 1 _ (abs_nonneg ((Λ : ℝ) / P))
      (fun i u n k z ↦ by simpa only [O, inwardProfileOperators, Derivation.coeFn_coe, Nat.add_zero] using jetSeminorm_fastSpatialDerivation₁_le P Λ u n k z)
    have hS := h.map (fun i ↦ (O i).space₁) 1 0 1 zero_le_one
      (fun i u n k z ↦ by simpa only [O, inwardProfileOperators, Derivation.coeFn_coe, Nat.add_zero, one_mul] using jetSeminorm_spatialDerivation₁_le u n k z)
    simpa only [profileChartDerivative, pow_one] using hA.add (hS.shift 1 hW)
  have hc₂ {e : ℕ} {p : ∀ i, (SlowProfile (a i))[X]} (h : InwardPolyBudget a W e p) :
      InwardPolyBudget a W e (fun i ↦ profileChartDerivative (O i).angle₂ (O i).space₂ (p i)) := by
    have hA := h.map (fun i ↦ (O i).angle₂) 0 1 _ (abs_nonneg ((Λ : ℝ) / P))
      (fun i u n k z ↦ by simpa only [O, inwardProfileOperators, Derivation.coeFn_coe, Nat.add_zero] using jetSeminorm_fastSpatialDerivation₂_le P Λ u n k z)
    have hS := h.map (fun i ↦ (O i).space₂) 1 0 1 zero_le_one
      (fun i u n k z ↦ by simpa only [O, inwardProfileOperators, Derivation.coeFn_coe, Nat.add_zero, one_mul] using jetSeminorm_spatialDerivation₂_le u n k z)
    simpa only [profileChartDerivative, pow_one] using hA.add (hS.shift 1 hW)
  have htwo : InwardPolyBudget a W 0 (fun i ↦ C (2 : SlowProfile (a i))) := by
    simpa only [map_ofNat] using (InwardPolyBudget.rat (a := a) hW 2)
  have hone : InwardPolyBudget a W 0 (fun i ↦ (1 : (SlowProfile (a i))[X])) := by
    simpa only [map_one] using (InwardPolyBudget.rat (a := a) hW 1)
  have hhalf := InwardPolyBudget.rat (a := a) hW (1 / 2)
  have hκ := InwardPolyBudget.coordinate (a := a) hW ht htW
  have hℓ : InwardPolyBudget a W 0 (fun i ↦ C (ell (a i) ℓ)) :=
    InwardPolyBudget.const _ (fun n k ↦ ⟨|ℓ|, abs_nonneg _, fun i z l hl w hw ↦
      by rw [pow_zero, mul_one]; exact jetSeminorm_ell_le ℓ l w z⟩) hW
  let r := fun i ↦ profileVelocityPolynomial N (O i) (F i) (H i) (Gb i)
  have hr : InwardPolyBudget a W 1 r := by
    simpa only [r, profileVelocityPolynomial, V, pow_one] using
      htwo.mul (((hx hF).shift 1 hW).add ((hs hV).shift 2 hW)) hW
  have hLin : InwardPolyBudget a W 1 (fun i ↦ flatLinearPolynomial N (O i) (F i) (H i) (Gb i)) := by
    have hV₂ := hV.shift 2 hW
    simpa only [flatLinearPolynomial, V, r, pow_one] using
      ((htime hr).shift 1 hW).add (hhalf.mul ((hc₁ (hc₁ hV₂)).add (hc₂ (hc₂ hV₂))) hW)
  have hforce : InwardPolyBudget a W 0 (fun i ↦ X ^ 4 * C (2 * ell (a i) ℓ)) := by
    simpa only [map_mul] using (htwo.mul hℓ hW).shift 4 hW
  have hu := hκ.mul hr hW
  refine ⟨hu, ?_⟩
  have h1u := (hone.weaken (show 0 ≤ 2 by omega) hW).add hu
  have hbase := hLin.add (hforce.weaken (show 0 ≤ 1 by omega) hW)
  have hleft := (h1u.mul hbase hW).weaken (show 2 + 1 ≤ 4 by omega) hW
  have hright := (hκ.mul hu hW).mul (((hs hr).shift 2 hW).add ((hx hr).shift 1 hW)) hW
  have hneg := (hr.shift 2 hW).neg.weaken (show 1 ≤ 4 by omega) hW
  simpa only [inwardFlatNumerator, r, sub_eq_add_neg, pow_one] using (hleft.add hright).add hneg

private theorem radialPotentialCoeff_eq {a : ℝ} (c : ℕ → ℝ) (ℓ : ℝ) (j : ℕ)
    (hj : j % 2 = 0) :
    radialPotentialCoeff a c ℓ j =
      ell a (c (j / 2 + 1) * ℓ ^ (j / 2 + 1) / (2 * ((j / 2 + 1 : ℕ) : ℝ))) *
        (kappa a ^ (j / 2 + 1) - 1) := by
  apply SlowProfile.ext
  intro z q
  let E := SlowProfile.eval z
  have hpow (k : ℕ) : (RapidSeries.constant (z.val.1 : ℂ)) ^ k =
      RapidSeries.constant ((z.val.1 : ℂ) ^ k) := by
    induction k with
    | zero => exact RapidSeries.ext fun i ↦ by simp [RapidSeries.one_apply]
    | succ k ih => rw [pow_succ, ih, RapidSeries.constant_mul, pow_succ]
  rw [radialPotentialCoeff_apply]
  change _ = E (_ * (_ - _)) q
  simp only [map_mul, map_sub, map_pow, map_one, E, eval_inward_kappa, eval_inward_ell, hpow]
  rw [mul_sub, mul_one, RapidSeries.constant_mul, RapidSeries.sub_apply]
  simp only [radialProfilePotentialCoeff, hj, ite_true, RapidSeries.constant_apply,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private theorem radial_series_budget {ι : Type*} {a : ι → ℝ}
    {W : ∀ i, profileDomain (a i) → ℝ} (N : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (hW : ∀ i z, 1 ≤ W i z) (ht : ∀ i (z : profileDomain (a i)), 0 ≤ z.val.1)
    (htW : ∀ i z, 1 + z.val.1 ≤ W i z) :
    InwardPolyBudget a W 1 (fun i ↦ profilePolynomial N (radialPotentialCoeff (a i) c ℓ)) := by
  classical
  have hone : InwardPolyBudget a W 0 (fun i ↦ C (1 : SlowProfile (a i))) := by
    simpa only [map_one] using (InwardPolyBudget.rat (a := a) hW 1)
  have hκ := InwardPolyBudget.coordinate (a := a) hW ht htW
  have hpow (k : ℕ) : InwardPolyBudget a W k (fun i ↦ C (kappa (a i) ^ k)) := by
    induction k with
    | zero => simpa only [pow_zero] using hone
    | succ k ih => simpa only [pow_succ, map_mul] using ih.mul hκ hW
  have hcoeff (j : ℕ) : InwardPolyBudget a W (j + 1)
      (fun i ↦ C (radialPotentialCoeff (a i) c ℓ j)) := by
    by_cases hj : j % 2 = 0
    · simp_rw [radialPotentialCoeff_eq c ℓ j hj, sub_eq_add_neg, map_mul]
      have hs (b : ℝ) : InwardPolyBudget a W 0 (fun i ↦ C (ell (a i) b)) :=
        InwardPolyBudget.const _ (fun n k ↦ ⟨|b|, abs_nonneg _, fun i z l hl w hw ↦
          by rw [pow_zero, mul_one]; exact jetSeminorm_ell_le b l w z⟩) hW
      have hh := (hpow (j / 2 + 1)).add ((hone.weaken (Nat.zero_le _) hW).neg)
      simpa only [Nat.zero_add, map_add, map_neg] using
        ((hs _).mul hh hW).weaken (show 0 + (j / 2 + 1) ≤ j + 1 by omega) hW
    · have hz (i : ι) : radialPotentialCoeff (a i) c ℓ j = 0 := by
        apply SlowProfile.ext
        intro z q
        simp [radialProfilePotentialCoeff, hj]
      simp_rw [hz]
      exact InwardPolyBudget.const _ (fun n k ↦ ⟨0, le_rfl, by simp⟩) hW
  apply InwardPolyBudget.of_series N _ _ hW
  intro n k
  choose B hB hb using fun j ↦ (hcoeff j).2 n k
  refine ⟨∑ j ∈ range N, B j, sum_nonneg fun j _ ↦ hB j, ?_⟩
  intro i j hj z l hl w hw
  have hb' := hb j i 0 z l hl w hw
  rw [coeff_C_zero, Nat.zero_add] at hb'
  exact hb'.trans (mul_le_mul_of_nonneg_right
    (single_le_sum (fun j _ ↦ hB j) (mem_range.mpr hj))
    (pow_nonneg (zero_le_one.trans (hW i z)) _))

private theorem inward_flat_remainder_uniform {ι : Type*} {a : ι → ℝ}
    {W : ∀ i, profileDomain (a i) → ℝ} (P d Λ N : ℕ) (ℓ : ℝ)
    (F H Gb : ∀ i, ℕ → SlowProfile (a i)) (ha : ∀ i, 0 < a i)
    (hW : ∀ i z, 1 ≤ W i z) (htW : ∀ i z, 1 + z.val.1 ≤ W i z)
    (hF : InwardPolyBudget a W 1 (fun i ↦ profilePolynomial N (F i)))
    (hH : InwardPolyBudget a W 1 (fun i ↦ profilePolynomial N (H i)))
    (hGb : InwardPolyBudget a W 1 (fun i ↦ profilePolynomial N (Gb i))) :
    ∃ δ > (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ i m (z : profileDomain (a i)) θ x ε,
      0 < ε → ε * W i z ^ 3 ≤ δ →
      let O := inwardProfileOperators (a i) P d Λ
      let Q := inwardFlatNumerator N O (kappa (a i)) (ell (a i) ℓ) (F i) (H i) (Gb i)
      let φ := layerProfileReconstruct z d θ x
      let E := layerPolynomialEval φ ε
      let v := 1 + φ (kappa (a i)) * E (profileVelocityPolynomial N O (F i) (H i) (Gb i))
      (1 / 2 : ℝ) ≤ ‖v‖ ∧
        ‖(inwardScaledFlatResidual N O (kappa (a i)) (inwardProfileBackground (a i) (ha i))
            (ell (a i) ℓ) (F i) (H i) (Gb i) φ ε -
          E (profilePolynomial (m + 2) Q.coeff) / v) / (ε : ℂ) ^ 2‖ ≤
          C₀ * W i z ^ 6 * (ε * W i z) ^ m := by
  obtain ⟨hu, hQ⟩ := inward_numerator_uniform_budgets P d Λ N ℓ F H Gb hW
    (fun i z ↦ ((ha i).trans_le z.property.1).le) htW hF hH hGb
  dsimp only at hu hQ
  have hu₀ (i : ι) (j : ℕ) (hj : j < 1) :
      (C (kappa (a i)) * profileVelocityPolynomial N (inwardProfileOperators (a i) P d Λ)
        (F i) (H i) (Gb i)).coeff j = 0 := by
    have hj : j = 0 := by omega
    subst j
    simp [profileVelocityPolynomial]
  obtain ⟨U, hU, hvel⟩ := hu.eval_bound 1 hu₀ d hW
  obtain ⟨B, hB, htail⟩ := hQ.eval_tail_bound d hW
  let δ := 1 / (2 * (U + 1))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, 2 * B, by positivity, ?_⟩
  intro i m z θ x ε hε hsmall O Q φ E v
  have hWi := hW i z
  have hδle : δ ≤ 1 := by
    dsimp only [δ]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hεW : ε * W i z ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using pow_le_pow_right₀ hWi (show 1 ≤ 3 by omega)) hε.le).trans
      (hsmall.trans hδle)
  let u := φ (kappa (a i)) * E (profileVelocityPolynomial N O (F i) (H i) (Gb i))
  have heval : E (C (kappa (a i)) * profileVelocityPolynomial N O (F i) (H i) (Gb i)) = u := by
    rw [map_mul]
    exact congrArg (fun t : ℂ ↦ t * E (profileVelocityPolynomial N O (F i) (H i) (Gb i)))
      (eval₂_C φ (ε : ℂ))
  have huB : ‖u‖ ≤ 1 / 2 := by
    have h := hvel i z θ x ε hε.le hεW
    change ‖E (C (kappa (a i)) * profileVelocityPolynomial N O (F i) (H i) (Gb i))‖ ≤ _ at h
    rw [heval, pow_one] at h
    refine h.trans ?_
    calc
      _ = U * (ε * W i z ^ 3) := by ring
      _ ≤ U * δ := mul_le_mul_of_nonneg_left hsmall hU
      _ ≤ _ := by
        dsimp only [δ]
        rw [← mul_div_assoc, mul_one]
        apply (div_le_iff₀ (by positivity)).2
        linarith
  have hv : (1 / 2 : ℝ) ≤ ‖v‖ := by
    have h := norm_sub_le v u
    have h' : v - u = 1 := by change 1 + u - u = 1; ring
    rw [h', norm_one] at h
    linarith only [h, huB]
  have hv₀ : v ≠ 0 := by
    intro he
    rw [he, norm_zero] at hv
    norm_num at hv
  have hEq := inwardScaledFlatResidual_eq_div_numerator N O (kappa (a i))
    (inwardProfileBackground (a i) (ha i)) (ell (a i) ℓ) (F i) (H i) (Gb i)
      φ ε (kappa_mul_inward_profile_background (ha i)) hv₀
  rw [hEq]
  refine ⟨hv, ?_⟩
  change ‖(E Q / v - E (profilePolynomial (m + 2) Q.coeff) / v) / (ε : ℂ) ^ 2‖ ≤ _
  rw [← sub_div, ← map_sub, norm_div, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hε.le]
  have htail' : ‖E (Q - profilePolynomial (m + 2) Q.coeff)‖ ≤
      B * W i z ^ 4 * (ε * W i z) ^ (m + 2) := htail i (m + 2) z θ x ε hε.le hεW
  calc
    _ ≤ ((B * W i z ^ 4 * (ε * W i z) ^ (m + 2)) / (1 / 2)) / ε ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hv).trans
        (div_le_div_of_nonneg_right htail' (by norm_num))
    _ = _ := by
      rw [pow_add, mul_pow ε]
      field_simp [hε.ne']

namespace InwardSequenceStage

/-- At any later stage, truncating to its available fast and slow coefficients
leaves the flat residual coefficients through an earlier stage unchanged. -/
theorem History.coeff_flatRationalResidualPolynomial_eq
    {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile a (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN hΛ p c ℓ M S) (ha : 0 < a)
    {r s j K : ℕ} (hrs : r ≤ s) (hs : s ≤ M) (hj : j ≤ r + 2) (hK : j + 1 < K)
    (u : ι) (k : Fin (P u).count) :
    let A := incidentLabels hN hΛ
    let O := inwardProfileOperators a A.P A.d Λ
    let V (n m : ℕ) := ((S n).slow u m).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let Gb := radialPotentialCoeff a c ℓ
    (flatRationalResidualPolynomial K O (kappa a) (inwardProfileBackground a ha) (ell a ℓ)
      (truncateProfile (s + 3) ((S s).fast u k)) (truncateProfile (s + 1) (V s)) Gb).coeff (j + 2) =
        profileResidualCoeff O (kappa a) (ell a ℓ) j ((S r).fast u k) (V r) Gb := by
  classical
  intro A O V Gb
  let H := truncateProfile (s + 1) (V s)
  let F := truncateProfile (s + 3) ((S s).fast u k)
  have hzero (i : ℕ) : ∃ g : ProfilePoint → ℂ, ∃ hg : ContDiffOn ℝ ∞ g (profileDomain a),
      H i = zeroMode g hg := by
    by_cases hi : i < s + 1
    · dsimp only [H, truncateProfile, V]
      rw [ite_eq_left hi]
      exact ⟨_, _, inwardBackgroundProfile_eq_zeroMode ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside ((S s).slow u i).smooth⟩
    · refine ⟨0, contDiffOn_const, ?_⟩
      dsimp only [H, truncateProfile]
      rw [ite_eq_right hi]
      exact SlowProfile.ext fun z q ↦ by simp
  choose g hg hg₀ using hzero
  have hH : H = fun i ↦ zeroMode (g i) (hg i) := funext hg₀
  change (flatRationalResidualPolynomial K O (kappa a) (inwardProfileBackground a ha)
      (ell a ℓ) F H Gb).coeff (j + 2) = _
  calc
    _ = profileResidualCoeff O (kappa a) (ell a ℓ) j F H Gb := by
      rw [hH]
      exact inward_flat_residual_radial_coeff_eq A.P A.d Λ ha ℓ c hK F g hg
    _ = profileResidualCoeff O (kappa a) (ell a ℓ) j ((S s).fast u k) H Gb := by
      rw [profileResidualCoeff_eq_add_of_agree_below O (kappa a) (ell a ℓ) H Gb
        (F' := F) (F := (S s).fast u k)
        (fun i hi ↦ ite_eq_left (show i < s + 3 by omega))]
      have hF : F j = (S s).fast u k j := ite_eq_left (by omega)
      rw [hF, sub_self, add_zero]
    _ = profileResidualCoeff O (kappa a) (ell a ℓ) j ((S s).fast u k) (V s) Gb :=
      profileResidualCoeff_eq_of_slow_agree_below O (kappa a) (ell a ℓ) _ Gb
        (i := s + 3) (by omega) (fun i hi ↦ ite_eq_left (by omega))
    _ = _ := hist.residual_eq_through_top P hrs hs hj u k

/-- The low part of the exact numerator consists of the retained profile
residuals multiplied by the normalized velocity, with the two degree shifts.
The residuals can be read from any earlier stage whose top order is retained. -/
theorem History.truncate_inwardFlatNumerator_eq
    {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile a (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN hΛ p c ℓ M S) (ha : 0 < a)
    {r s K : ℕ} (hrs : r ≤ s) (hs : s ≤ M) (hK : r + 3 < K)
    (u : ι) (k : Fin (P u).count) :
    let A := incidentLabels hN hΛ
    let O := inwardProfileOperators a A.P A.d Λ
    let V (n m : ℕ) := ((S n).slow u m).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let Gb := radialPotentialCoeff a c ℓ
    let F := truncateProfile (s + 3) ((S s).fast u k)
    let H := truncateProfile (s + 1) (V s)
    let Q := inwardFlatNumerator K O (kappa a) (ell a ℓ) F H Gb
    let v := 1 + C (kappa a) * profileVelocityPolynomial K O F H Gb
    let R := profilePolynomial (r + 3) (fun j ↦
      profileResidualCoeff O (kappa a) (ell a ℓ) j ((S r).fast u k) (V r) Gb)
    profilePolynomial (r + 5) Q.coeff =
      profilePolynomial (r + 5) (v * (X ^ 2 * R)).coeff := by
  intro A O V Gb F H Q v R
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_profilePolynomial, coeff_profilePolynomial]
  by_cases hj : j < r + 5
  · rw [ite_eq_left hj, ite_eq_left hj]
    exact (coeff_inwardFlatNumerator_eq (N := K) (j := j) (by omega) (by omega) O (kappa a)
      (inwardProfileBackground a ha) (ell a ℓ) F H Gb (kappa_mul_inward_profile_background ha)).trans
      (coeff_mul_eq_of_agree v _ (X ^ 2 * R) j (fun i hi ↦ by
        by_cases hi₂ : i < 2
        · rw [coeff_flatRationalResidualPolynomial_eq_zero_of_lt_two _ _ _ _ _ _ _ _ hi₂,
            coeff_X_pow_mul', ite_eq_right (by omega)]
        · rw [coeff_X_pow_mul', ite_eq_left (by omega), coeff_profilePolynomial,
            ite_eq_left (show i - 2 < r + 3 by omega)]
          have h := hist.coeff_flatRationalResidualPolynomial_eq P ha hrs hs
            (j := i - 2) (K := K) (by omega) (by omega) u k
          rwa [show i - 2 + 2 = i by omega] at h))
  · rw [ite_eq_right hj, ite_eq_right hj]

private theorem History.inward_series_budgets_of_varying_starts
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (hfast₀ : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) (K : ℕ) :
    let I := (Σ u : ι, Fin (P u).count) × Fin (M + 1)
    let a' (i : I) := a i.1.1
    let W (i : I) (z : profileDomain (a' i)) := D₁ i.1.1 ^ 8 * (1 + z.val.1)
    let F (i : I) := truncateProfile (i.2.val + 3) ((S i.1.1 i.2.val).fast () i.1.2)
    let H (i : I) := truncateProfile (i.2.val + 1) (fun j ↦
      ((S i.1.1 i.2.val).slow () j).chart ((P i.1.1).centers i.1.2)
        (P i.1.1).chart_pos (P i.1.1).chart_lt (P i.1.1).chart_inside)
    let Gb (i : I) := radialPotentialCoeff (a' i) c ℓ
    (∀ i z, 1 ≤ W i z) ∧ (∀ i z, 1 + z.val.1 ≤ W i z) ∧
      InwardPolyBudget a' W 1 (fun i ↦ profilePolynomial K (F i)) ∧
      InwardPolyBudget a' W 1 (fun i ↦ profilePolynomial K (H i)) ∧
      InwardPolyBudget a' W 1 (fun i ↦ profilePolynomial K (Gb i)) := by
  intro I a' W F H Gb
  have ha₀ (u : ι) : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  have hinit : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (∅ : Set (ℝ × ℝ)) b s z *
          ((S u 0).fast () k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
    intro n j b s
    obtain ⟨C, hC, h⟩ := hfast₀ n j b
    refine ⟨C, hC, fun u k m hm l hl w hw z ↦ ?_⟩
    simpa only [profileSlowWeight, Metric.infDist_empty, add_zero, one_pow, mul_one] using
      h u k m hm l hl w hw z
  have hjet := History.exists_uniform_weighted_jets_of_varying_starts P hist ha hD hJ hD₁
    B hB (fun _ _ ↦ ∅) hinit hslow₀
  have ht (i : I) (z : profileDomain (a' i)) : 0 ≤ z.val.1 :=
    (ha₀ i.1.1).le.trans z.property.1
  have htW (i : I) (z : profileDomain (a' i)) : 1 + z.val.1 ≤ W i z := by
    exact le_mul_of_one_le_left (by linarith only [ht i z]) (one_le_pow₀ (hD₁ i.1.1))
  have hW (i : I) (z : profileDomain (a' i)) : 1 ≤ W i z :=
    (le_add_of_nonneg_right (ht i z)).trans (htW i z)
  have hscale (i : I) (z : profileDomain (a' i)) (m : ℕ) :
      D₁ i.1.1 ^ (8 * m + 2) ≤ W i z ^ (m + 1) := by
    have hbase : D₁ i.1.1 ^ 8 ≤ W i z :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (ht i z))
    calc
      _ ≤ D₁ i.1.1 ^ (8 * (m + 1)) := pow_le_pow_right₀ (hD₁ i.1.1) (by omega)
      _ = (D₁ i.1.1 ^ 8) ^ (m + 1) := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hbase _
  have hF : InwardPolyBudget a' W 1 (fun i ↦ profilePolynomial K (F i)) := by
    apply InwardPolyBudget.of_series _ _ _ hW
    intro n k
    obtain ⟨C, hC, hf, _⟩ := hjet n k 0 0
    refine ⟨C, hC, fun i j hj z l hl w hw ↦ ?_⟩
    have hW₀ := zero_le_one.trans (hW i z)
    change (truncateProfile (i.2.val + 3) ((S i.1.1 i.2.val).fast () i.1.2) j).jetSeminorm
      l w z ≤ _
    rw [truncateProfile]
    split
    · have hh := hf i.2.val (Nat.le_of_lt_succ i.2.isLt) i.1.1 i.1.2 j (by omega) l hl w hw z
      simp only [profileSlowWeight, pow_zero, one_mul, mul_one] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ (hD₁ i.1.1) (by omega : 8 * j ≤ 8 * j + 2)).trans
          (hscale i z j)) hC)
    · rw [jetSeminorm_zero]
      positivity
  obtain ⟨L, hL, hTransfer⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  have hH : InwardPolyBudget a' W 1 (fun i ↦ profilePolynomial K (H i)) := by
    apply InwardPolyBudget.of_series _ _ _ hW
    intro n k
    classical
    choose C hC _ hslow using fun l : ℕ ↦ hjet l k 0 0
    refine ⟨∑ l ∈ range (n + 1), L l * C l, sum_nonneg (fun l _ ↦ mul_nonneg (hL l) (hC l)),
      fun i j hj z l hl w hw ↦ ?_⟩
    have hW₀ := zero_le_one.trans (hW i z)
    dsimp only [H, truncateProfile]
    split
    · have hjet := hslow l i.2.val (Nat.le_of_lt_succ i.2.isLt) i.1.1 j (by omega)
      simp only [pow_zero, div_one] at hjet
      have hscale₀ := zero_le_one.trans (hD₁ i.1.1)
      have hChart := hTransfer (hD i.1.1) (hJ i.1.1) ((P i.1.1).centers i.1.2)
        ((S i.1.1 i.2.val).slow () j).smooth (fun _ _ _ ↦ rfl)
        (fun _ ↦ C l * D₁ i.1.1 ^ (8 * j + 2))
        (fun _ _ ↦ mul_nonneg (hC l) (pow_nonneg hscale₀ _)) l w hjet z
      have hh : (((S i.1.1 i.2.val).slow () j).chart ((P i.1.1).centers i.1.2)
          (P i.1.1).chart_pos (P i.1.1).chart_lt (P i.1.1).chart_inside).jetSeminorm l w z ≤
          L l * (C l * D₁ i.1.1 ^ (8 * j + 2)) := hChart
      refine hh.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul (single_le_sum (fun j _ ↦ mul_nonneg (hL j) (hC j))
        (mem_range.mpr (Nat.lt_succ_of_le hl))) (hscale i z j) (pow_nonneg hscale₀ _)
        (sum_nonneg (fun j _ ↦ mul_nonneg (hL j) (hC j)))
    · rw [jetSeminorm_zero]
      exact mul_nonneg (sum_nonneg (fun j _ ↦ mul_nonneg (hL j) (hC j))) (pow_nonneg hW₀ _)
  have hGb : InwardPolyBudget a' W 1 (fun i ↦ profilePolynomial K (Gb i)) :=
    radial_series_budget K c ℓ hW ht htW
  exact ⟨hW, htW, hF, hH, hGb⟩

/-- The flat numerator and the nonconstant part of the normalized velocity have
common finite coefficient cutoffs over all stages and charts of a family of
singleton histories. At any prescribed slow derivative and lattice weight
orders, their coefficients satisfy the respective growth bounds with losses
four and two relative to the polynomial degree. The cutoffs are independent
of both seminorm orders. -/
theorem History.exists_uniform_flat_coefficient_jet_budgets_of_varying_starts
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (hfast₀ : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) (K : ℕ) :
    let A := incidentLabels hN hΛ
    let F (u : ι) (r : ℕ) (k : Fin (P u).count) :=
      truncateProfile (r + 3) ((S u r).fast () k)
    let H (u : ι) (r : ℕ) (k : Fin (P u).count) :=
      truncateProfile (r + 1) (fun j ↦ ((S u r).slow () j).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside)
    let Gb (u : ι) := radialPotentialCoeff (a u) c ℓ
    let O (u : ι) := inwardProfileOperators (a u) A.P A.d Λ
    let Q (u : ι) (r : ℕ) (k : Fin (P u).count) :=
      inwardFlatNumerator K (O u) (kappa (a u)) (ell (a u) ℓ) (F u r k) (H u r k) (Gb u)
    let V (u : ι) (r : ℕ) (k : Fin (P u).count) :=
      C (kappa (a u)) * profileVelocityPolynomial K (O u) (F u r k) (H u r k) (Gb u)
    ∃ Lq Lv : ℕ,
      (∀ u r, r ≤ M → ∀ k j, Lq ≤ j → (Q u r k).coeff j = 0) ∧
      (∀ u r, r ≤ M → ∀ k j, Lv ≤ j → (V u r k).coeff j = 0) ∧
      ∀ n b : ℕ, ∃ Bq ≥ (0 : ℝ), ∃ Bv ≥ (0 : ℝ),
        ∀ u r, r ≤ M → ∀ k j (z : profileDomain (a u)), ∀ l ≤ n, ∀ w ≤ b,
          let W := D₁ u ^ 8 * (1 + z.val.1)
          ((Q u r k).coeff j).jetSeminorm l w z ≤ Bq * W ^ (j + 4) ∧
            ((V u r k).coeff j).jetSeminorm l w z ≤ Bv * W ^ (j + 2) := by
  intro A F₀ H₀ Gb₀ O Q V
  let I := (Σ u : ι, Fin (P u).count) × Fin (M + 1)
  let a' (i : I) := a i.1.1
  let W (i : I) (z : profileDomain (a' i)) := D₁ i.1.1 ^ 8 * (1 + z.val.1)
  let F (i : I) := F₀ i.1.1 i.2.val i.1.2
  let H (i : I) := H₀ i.1.1 i.2.val i.1.2
  let Gb (i : I) := Gb₀ i.1.1
  obtain ⟨hW, htW, hF, hH, hGb⟩ :=
    History.inward_series_budgets_of_varying_starts P hist ha hD hJ hD₁ B hB hfast₀ hslow₀ K
  have ht (i : I) (z : profileDomain (a' i)) : 0 ≤ z.val.1 :=
    ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha i.1.1).1).trans z.property.1
  obtain ⟨hV, hQ⟩ := inward_numerator_uniform_budgets A.P A.d Λ K ℓ F H Gb hW ht htW hF hH hGb
  obtain ⟨Lq, hLq⟩ := hQ.1
  obtain ⟨Lv, hLv⟩ := hV.1
  refine ⟨Lq, Lv, ?_, ?_, ?_⟩
  · intro u r hr k j hj
    exact hLq (⟨u, k⟩, ⟨r, Nat.lt_succ_of_le hr⟩) j hj
  · intro u r hr k j hj
    exact hLv (⟨u, k⟩, ⟨r, Nat.lt_succ_of_le hr⟩) j hj
  · intro n b
    obtain ⟨Bq, hBq, hq⟩ := hQ.2 n b
    obtain ⟨Bv, hBv, hv⟩ := hV.2 n b
    refine ⟨Bq, hBq, Bv, hBv, ?_⟩
    intro u r hr k j z l hl w hw
    let i : I := (⟨u, k⟩, ⟨r, Nat.lt_succ_of_le hr⟩)
    exact ⟨hq i j z l hl w hw, hv i j z l hl w hw⟩

/-- One constant controls the reconstructed flat truncation remainder for all
charts and all stages of a family of singleton histories. The low numerator
coefficients are retained through order `r + 4`, leaving order `r + 3` after
the two inverse powers of the parameter. The denominator is bounded below
on the common smallness region. -/
theorem History.exists_uniform_flat_truncation_remainder_of_varying_starts
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (hfast₀ : ∀ n j b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        (1 + |z.val.1|) ^ b * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) :
    ∃ δ > (0 : ℝ), ∃ C₀ ≥ (0 : ℝ), ∀ u (r : ℕ), r ≤ M → ∀ k
      (z : profileDomain (a u)) (θ : ℝ × ℝ) (x ε : ℝ), 0 < ε →
      let W := D₁ u ^ 8 * (1 + z.val.1)
      ε * W ^ 3 ≤ δ →
      let A := incidentLabels hN hΛ
      let O := inwardProfileOperators (a u) A.P A.d Λ
      let F := truncateProfile (r + 3) ((S u r).fast () k)
      let H := truncateProfile (r + 1) (fun j ↦ ((S u r).slow () j).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside)
      let Gb := radialPotentialCoeff (a u) c ℓ
      let Q := inwardFlatNumerator (M + 4) O (kappa (a u)) (ell (a u) ℓ) F H Gb
      let φ := layerProfileReconstruct z A.d θ x
      let E := layerPolynomialEval φ ε
      let v := 1 + φ (kappa (a u)) * E (profileVelocityPolynomial (M + 4) O F H Gb)
      (1 / 2 : ℝ) ≤ ‖v‖ ∧
        ‖(inwardScaledFlatResidual (M + 4) O (kappa (a u))
            (inwardProfileBackground (a u) ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1))
            (ell (a u) ℓ) F H Gb φ ε -
          E (profilePolynomial (r + 5) Q.coeff) / v) / (ε : ℂ) ^ 2‖ ≤
          C₀ * W ^ 6 * (ε * W) ^ (r + 3) := by
  let A := incidentLabels hN hΛ
  have ha₀ (u : ι) : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  let I := (Σ u : ι, Fin (P u).count) × Fin (M + 1)
  let a' (i : I) := a i.1.1
  let W (i : I) (z : profileDomain (a' i)) := D₁ i.1.1 ^ 8 * (1 + z.val.1)
  let F (i : I) := truncateProfile (i.2.val + 3) ((S i.1.1 i.2.val).fast () i.1.2)
  let H (i : I) := truncateProfile (i.2.val + 1) (fun j ↦
    ((S i.1.1 i.2.val).slow () j).chart ((P i.1.1).centers i.1.2)
      (P i.1.1).chart_pos (P i.1.1).chart_lt (P i.1.1).chart_inside)
  let Gb (i : I) := radialPotentialCoeff (a' i) c ℓ
  obtain ⟨hW, htW, hF, hH, hGb⟩ :=
    History.inward_series_budgets_of_varying_starts P hist ha hD hJ hD₁ B hB hfast₀ hslow₀ (M + 4)
  obtain ⟨δ, hδ, C, hC, h⟩ := inward_flat_remainder_uniform A.P A.d Λ (M + 4) ℓ
    F H Gb (fun i ↦ ha₀ i.1.1) hW htW hF hH hGb
  refine ⟨δ, hδ, C, hC, fun u r hr k z θ x ε hε ↦ ?_⟩
  let i : I := (⟨u, k⟩, ⟨r, Nat.lt_succ_of_le hr⟩)
  exact h i (r + 3) z θ x ε hε

end InwardSequenceStage

/-- On the paper's moving slab, the scale condition costs a factor `27 ε^(23/32)`. The order-`m`
unscaled remainder factor gains `29/32` powers per degree and has the fixed loss `9/16`. -/
theorem inward_flat_remainder_scale_le {ε D₁ κ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hD₁ : 1 ≤ D₁) (hκ : 0 ≤ κ)
    (hD : D₁ ^ 8 ≤ ε ^ (-(1 / 16) : ℝ))
    (ht : κ ≤ 2 * ε ^ (-(1 / 32) : ℝ)) (m : ℕ) :
    let W := D₁ ^ 8 * (1 + κ)
    ε * W ^ 3 ≤ 27 * ε ^ (23 / 32 : ℝ) ∧
      W ^ 6 * (ε * W) ^ m ≤ 3 ^ (m + 6) *
        ε ^ ((29 / 32 : ℝ) * (m : ℝ) - 9 / 16) := by
  intro W
  have h₁ : 1 ≤ ε ^ (-(1 / 32) : ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hε hε₁
      (by norm_num : -(1 / 32 : ℝ) ≤ 0)
  have hW₀ : 0 ≤ W := by dsimp only [W]; positivity
  have hW : W ≤ 3 * ε ^ (-(3 / 32) : ℝ) := by
    calc
      _ ≤ ε ^ (-(1 / 16) : ℝ) * (3 * ε ^ (-(1 / 32) : ℝ)) :=
        mul_le_mul hD (by linarith only [h₁, ht]) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add hε]
        norm_num
  have hεW : ε * W ≤ 3 * ε ^ (29 / 32 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left hW hε.le).trans_eq ?_
    rw [mul_left_comm, mul_comm ε (ε ^ (-(3 / 32) : ℝ)), ← Real.rpow_add_one hε.ne']
    norm_num
  constructor
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW₀ hW 3) hε.le).trans_eq ?_
    have h₃ : (ε ^ (-(3 / 32) : ℝ)) ^ (3 : ℕ) = ε ^ (-(9 / 32) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      norm_num
    rw [mul_pow, h₃, mul_left_comm, mul_comm ε (ε ^ (-(9 / 32) : ℝ)),
      ← Real.rpow_add_one hε.ne']
    norm_num
  · refine (mul_le_mul (pow_le_pow_left₀ hW₀ hW 6)
      (pow_le_pow_left₀ (mul_nonneg hε.le hW₀) hεW m) (by positivity) (by positivity)).trans_eq ?_
    rw [mul_pow, mul_pow]
    have h₆ : (ε ^ (-(3 / 32) : ℝ)) ^ (6 : ℕ) = ε ^ (-(9 / 16) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]
      norm_num
    rw [h₆, ← Real.rpow_natCast (ε ^ (29 / 32 : ℝ)), ← Real.rpow_mul hε.le]
    rw [mul_mul_mul_comm, ← pow_add, add_comm 6 m, ← Real.rpow_add hε]
    congr 2
    ring

end

end NLW
