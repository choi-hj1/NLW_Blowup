module

public import NLW.Angular.LogCoefficient
public import NLW.Angular.RapidAlgebra
public import NLW.Radial.CommonSeries
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Formal coefficients of the flat inward profile residual

The polynomial variable is `ε`. Each extraction is made at an arbitrary sufficiently
large stage, after multiplying the residual by `ε²` to clear its two negative shifts.
-/

public section

open Finset Polynomial
open scoped BigOperators

namespace NLW

variable {A : Type*} [CommRing A] [Algebra ℚ A]

omit [Algebra ℚ A] in
private theorem coeff_X_mul (p : A[X]) (n : ℕ) :
    (X * p).coeff n = if 1 ≤ n then p.coeff (n - 1) else 0 := by
  simpa only [pow_one] using coeff_X_pow_mul' p 1 n

/-- Set the coefficients at and above the cutoff to zero. -/
@[expose] def truncateProfile (i : ℕ) (R : ℕ → A) (j : ℕ) : A :=
  if j < i then R j else 0

/-- The degree-`i` logarithmic term uses only velocity indices below `i`. -/
theorem logCoeff_eq_truncate (κ : A) (R : ℕ → A) (hR : R 0 = 0) (i : ℕ) :
    logCoeff κ R i = logCoeff κ (truncateProfile i R) i :=
  logCoeff_eq_of_agree_below κ hR (by simp [truncateProfile, hR])
    (fun j hj => by simp only [truncateProfile, ite_eq_left hj])

/-- The degree-`i+1` logarithmic term acquires exactly the indicated quadratic
correction when the index-`i` velocity is restored. -/
theorem logCoeff_succ_eq_truncate_add (κ : A) (R : ℕ → A) (hR : R 0 = 0)
    {i : ℕ} (hi : 2 ≤ i) :
    logCoeff κ R (i + 1) =
      logCoeff κ (truncateProfile i R) (i + 1) + κ ^ 2 * R 1 * R i := by
  have h := logCoeff_succ_sub_of_agree_below (R' := truncateProfile i R) κ hR
    (by simp [truncateProfile, hR]) hi (fun j hj => by simp only [truncateProfile, ite_eq_left hj])
  rw [truncateProfile, ite_eq_right (Nat.lt_irrefl i), sub_zero] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- At each lattice mode, the new velocity couples to the incident profile by
the actual lattice convolution. The factor `κ²` is multiplication by the square of
the bundled slow coefficient. -/
theorem logCoeff_succ_eq_truncate_add_lattice (κ : RapidSeries) (R : ℕ → RapidSeries)
    (hR : R 0 = 0) {i : ℕ} (hi : 2 ≤ i) (q : WaveLattice) :
    logCoeff κ R (i + 1) q = logCoeff κ (truncateProfile i R) (i + 1) q +
      latticeConv ((κ ^ 2 : RapidSeries) : WaveLattice → ℂ) (latticeConv (R 1) (R i)) q := by
  rw [logCoeff_succ_eq_truncate_add κ R hR hi, mul_assoc, RapidSeries.add_apply,
    RapidSeries.mul_apply]
  have hprod : ((R 1 * R i : RapidSeries) : WaveLattice → ℂ) =
      latticeConv (R 1) (R i) := funext (RapidSeries.mul_apply (R 1) (R i))
  rw [hprod]

/-- Form a finite potential or velocity series with its first coefficient at degree zero. -/
@[expose] noncomputable def profilePolynomial (N : ℕ) (f : ℕ → A) : A[X] :=
  ∑ j ∈ range N, monomial j (f j)

omit [Algebra ℚ A] in
/-- Extraction from a finite profile series. -/
theorem coeff_profilePolynomial (N : ℕ) (f : ℕ → A) (n : ℕ) :
    (profilePolynomial N f).coeff n = if n < N then f n else 0 := by
  classical
  rw [profilePolynomial, finsetSum_coeff]
  by_cases hn : n < N
  · rw [ite_eq_left hn, sum_eq_single_of_mem n (mem_range.mpr hn)]
    · exact coeff_monomial_same n (f n)
    · intro j _ hj
      exact coeff_monomial_of_ne (f j) (Ne.symm hj)
  · rw [ite_eq_right hn]
    apply sum_eq_zero
    intro j hj
    exact coeff_monomial_of_ne (f j) (by rintro rfl; exact hn (mem_range.mp hj))

/-- Apply a rational linear differential operator to each polynomial coefficient. -/
@[expose] noncomputable def profilePolyMap (D : A →ₗ[ℚ] A) (p : A[X]) : A[X] :=
  p.sum fun j a => monomial j (D a)

/-- Polynomial profile operators fix the formal variable. -/
theorem coeff_profilePolyMap (D : A →ₗ[ℚ] A) (p : A[X]) (n : ℕ) :
    (profilePolyMap D p).coeff n = D (p.coeff n) := by
  classical
  rw [profilePolyMap, Polynomial.sum, finsetSum_coeff]
  by_cases h : p.coeff n = 0
  · rw [h, map_zero]
    apply sum_eq_zero
    intro j hj
    exact coeff_monomial_of_ne _ (by rintro rfl; exact (mem_support_iff.mp hj) h)
  · rw [sum_eq_single_of_mem n (mem_support_iff.mpr h)]
    · exact coeff_monomial_same _ _
    · intro j _ hj
      exact coeff_monomial_of_ne _ (Ne.symm hj)

omit [Algebra ℚ A] in
/-- Coefficient extraction for the Cauchy powers used in the stationary logarithm. -/
theorem coeff_profile_pow (p : A[X]) (l n : ℕ) :
    (p ^ l).coeff n = cauchyPowCoeff p.coeff l n := by
  induction l generalizing n with
  | zero => simp [cauchyPowCoeff_zero, coeff_one]
  | succ l ih =>
    rw [pow_succ', coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, cauchyPowCoeff_succ]
    simp only [ih]

/-- Polynomial approximation to the stationary logarithm
`u - log(1+u)`, through the term of power `N`. -/
@[expose] noncomputable def profileLogPolynomial (N : ℕ) (u : A[X]) : A[X] :=
  ∑ l ∈ Ico 2 (N + 1), C (algebraMap ℚ A ((-1 : ℚ) ^ l / (l : ℚ))) * u ^ l

omit [Algebra ℚ A] in
private theorem cauchyPowCoeff_congr_through {f g : ℕ → A} {n : ℕ}
    (h : ∀ j ≤ n, f j = g j) (l : ℕ) :
    cauchyPowCoeff f l n = cauchyPowCoeff g l n := by
  induction l generalizing n with
  | zero => simp only [cauchyPowCoeff_zero]
  | succ l ih =>
    rw [cauchyPowCoeff_succ, cauchyPowCoeff_succ]
    apply sum_congr rfl
    intro j hj
    rw [h j (by have := mem_range.mp hj; omega),
      ih (fun k hk => h k (hk.trans (Nat.sub_le _ _)))]

/-- Extract a stationary logarithm coefficient from actual polynomial powers.
All higher powers vanish in that degree because the argument has zero constant term. -/
theorem coeff_profileLogPolynomial {N n : ℕ} (hn : n ≤ N) {u : A[X]}
    (κ : A) (R : ℕ → A) (hR : R 0 = 0)
    (hu : ∀ j ≤ n, u.coeff j = κ * R j) :
    (profileLogPolynomial N u).coeff n = logCoeff κ R n := by
  classical
  simp only [profileLogPolynomial, logCoeff, finsetSum_coeff, coeff_C_mul, coeff_profile_pow]
  have heq (l : ℕ) := cauchyPowCoeff_congr_through hu l
  rw [show (∑ l ∈ Ico 2 (N + 1),
      algebraMap ℚ A ((-1 : ℚ) ^ l / (l : ℚ)) * cauchyPowCoeff u.coeff l n) =
      ∑ l ∈ Ico 2 (N + 1),
      algebraMap ℚ A ((-1 : ℚ) ^ l / (l : ℚ)) *
        cauchyPowCoeff (fun j => κ * R j) l n from sum_congr rfl (fun l _ => by rw [heq l])]
  symm
  apply sum_subset (fun l hl => mem_Ico.mpr
    ⟨(mem_Ico.mp hl).1, by have := (mem_Ico.mp hl).2; omega⟩)
  · intro l hl hln
    have hnl : n < l := by
      have h₂ := (mem_Ico.mp hl).1
      by_contra! h'
      exact hln (mem_Ico.mpr ⟨h₂, by omega⟩)
    rw [cauchyPowCoeff_eq_zero_of_lt (show κ * R 0 = 0 by rw [hR, mul_zero]) hnl,
      mul_zero]

/-- Independent slow and fast derivatives, time phase derivative, and the two
components of each spatial derivative in the flat chart. -/
structure ProfileOperators (A : Type*) [CommRing A] [Algebra ℚ A] where
  slow : A →ₗ[ℚ] A
  fast : A →ₗ[ℚ] A
  time : A →ₗ[ℚ] A
  angle₁ : A →ₗ[ℚ] A
  angle₂ : A →ₗ[ℚ] A
  space₁ : A →ₗ[ℚ] A
  space₂ : A →ₗ[ℚ] A

/-- The higher potential coefficients, with the radial and slow contributions included. -/
@[expose] def profilePotential (F H Gb : ℕ → A) (j : ℕ) : A := Gb j + H j + F j

/-- The positive-order velocity perturbation. The constant coefficient is zero. -/
@[expose] def profileVelocity (D : ProfileOperators A) (F H Gb : ℕ → A) (i : ℕ) : A :=
  (if 1 ≤ i then 2 * D.fast (F (i - 1)) else 0) +
    (if 2 ≤ i then 2 * D.slow (profilePotential F H Gb (i - 2)) else 0)

/-- The incident coefficient is the fast derivative of the leading potential. -/
@[simp] theorem profileVelocity_one (D : ProfileOperators A) (F H Gb : ℕ → A) :
    profileVelocity D F H Gb 1 = 2 * D.fast (F 0) := by
  simp [profileVelocity]

/-- The only degree-`i` velocity contribution to `T_{i+1}` couples to the incident
velocity. Specialize the algebra multiplication to the product of the profiles. -/
theorem profile_logCoeff_succ_eq_truncate_add (D : ProfileOperators A) (κ : A)
    (F H Gb : ℕ → A) {i : ℕ} (hi : 2 ≤ i) :
    logCoeff κ (profileVelocity D F H Gb) (i + 1) =
      logCoeff κ (truncateProfile i (profileVelocity D F H Gb)) (i + 1) +
        κ ^ 2 * (2 * D.fast (F 0)) * profileVelocity D F H Gb i := by
  rw [logCoeff_succ_eq_truncate_add κ _ (by simp [profileVelocity]) hi, profileVelocity_one]

/-- The flat principal operator `2 ∂_Ω ∂ₓ + ½ 𝒦²`. -/
@[expose] def profilePrincipal (D : ProfileOperators A) (f : A) : A :=
  2 * D.time (D.fast f) +
    algebraMap ℚ A (1 / 2 : ℚ) * (D.angle₁ (D.angle₁ f) + D.angle₂ (D.angle₂ f))

/-- The slow linear term `2 ∂_Ω ∂κ + 𝒦 · ∂y`. -/
@[expose] def profileMixed (D : ProfileOperators A) (f : A) : A :=
  2 * D.time (D.slow f) + D.angle₁ (D.space₁ f) + D.angle₂ (D.space₂ f)

/-- The flat slow Laplacian. -/
@[expose] def profileLaplacian (D : ProfileOperators A) (f : A) : A :=
  D.space₁ (D.space₁ f) + D.space₂ (D.space₂ f)

/-- The left side of the profile equation (3.39). Terms with negative indices vanish. -/
@[expose] def profileResidualCoeff (D : ProfileOperators A) (κ ℓ : A)
    (i : ℕ) (F H Gb : ℕ → A) : A :=
  profilePrincipal D (F i) + (if 1 ≤ i then profileMixed D (F (i - 1)) else 0) +
    (if 2 ≤ i then
      algebraMap ℚ A (1 / 2 : ℚ) * profileLaplacian D (profilePotential F H Gb (i - 2)) else 0) +
    D.slow (logCoeff κ (profileVelocity D F H Gb) i) +
    D.fast (logCoeff κ (profileVelocity D F H Gb) (i + 1)) -
    profileVelocity D F H Gb i + (if i = 2 then 2 * ℓ else 0)

/-- The coefficientwise chart differential `𝒦ⱼ + ε ∂yⱼ`. -/
@[expose] noncomputable def profileChartDerivative (K Y : A →ₗ[ℚ] A) (p : A[X]) : A[X] :=
  profilePolyMap K p + X * profilePolyMap Y p

/-- The perturbative part of `2(∂κ+ε⁻¹∂ₓ)G` at polynomial stage `N`. -/
@[expose] noncomputable def profileVelocityPolynomial (N : ℕ) (D : ProfileOperators A)
    (F H Gb : ℕ → A) : A[X] :=
  C 2 * (X * profilePolyMap D.fast (profilePolynomial N F) +
    X ^ 2 * profilePolyMap D.slow (profilePolynomial N (profilePotential F H Gb)))

/-- Velocity extracted from the shifted potential. -/
theorem coeff_profileVelocityPolynomial {N i : ℕ} (hi : i < N) (D : ProfileOperators A)
    (F H Gb : ℕ → A) :
    (profileVelocityPolynomial N D F H Gb).coeff i = profileVelocity D F H Gb i := by
  simp only [profileVelocityPolynomial, profileVelocity, coeff_C_mul, coeff_add,
    coeff_X_mul, coeff_X_pow_mul', coeff_profilePolyMap, coeff_profilePolynomial,
    ite_eq_left (show i - 1 < N by omega), ite_eq_left (show i - 2 < N by omega)]
  by_cases h₁ : 1 ≤ i <;> by_cases h₂ : 2 ≤ i <;> simp [h₁, h₂, mul_add]

/-- The velocity polynomial comes from differentiating the full potential with
the two shifts in `∂κ + ε⁻¹∂ₓ`. This uses that the slow-only part has no fast derivative. -/
theorem profileVelocityPolynomial_eq_total (N : ℕ) (D : ProfileOperators A)
    (F H Gb : ℕ → A) (hx : ∀ j, D.fast (Gb j + H j) = 0) :
    profileVelocityPolynomial N D F H Gb =
      C 2 * (X * profilePolyMap D.fast (profilePolynomial N (profilePotential F H Gb)) +
        X ^ 2 * profilePolyMap D.slow (profilePolynomial N (profilePotential F H Gb))) := by
  have h : profilePolyMap D.fast (profilePolynomial N F) =
      profilePolyMap D.fast (profilePolynomial N (profilePotential F H Gb)) := by
    ext n
    simp only [coeff_profilePolyMap, coeff_profilePolynomial]
    by_cases hn : n < N
    · rw [ite_eq_left hn, ite_eq_left hn, profilePotential, map_add, hx, zero_add]
    · rw [ite_eq_right hn, ite_eq_right hn]
  unfold profileVelocityPolynomial
  rw [h]

/-- The time and angular terms of the flat residual with its singular shifts cleared. -/
@[expose] noncomputable def flatLinearPolynomial (N : ℕ) (D : ProfileOperators A)
    (F H Gb : ℕ → A) : A[X] :=
  let V := X ^ 2 * profilePolynomial N (profilePotential F H Gb)
  X * profilePolyMap D.time (profileVelocityPolynomial N D F H Gb) +
    C (algebraMap ℚ A (1 / 2 : ℚ)) *
      (profileChartDerivative D.angle₁ D.space₁ (profileChartDerivative D.angle₁ D.space₁ V) +
       profileChartDerivative D.angle₂ D.space₂ (profileChartDerivative D.angle₂ D.space₂ V))

/-- The polynomial stage of `ε²` times the flat residual, in the stationary-log form.
The term `-R` from differentiating `κR - log R` cancels the derivative of the background
`log κ` at order zero, leaving the negative velocity perturbation. -/
@[expose] noncomputable def flatResidualPolynomial (N : ℕ) (D : ProfileOperators A) (κ ℓ : A)
    (F H Gb : ℕ → A) : A[X] :=
  let r := profileVelocityPolynomial N D F H Gb
  let T := profileLogPolynomial N (C κ * r)
  flatLinearPolynomial N D F H Gb +
    X ^ 2 * profilePolyMap D.slow T + X * profilePolyMap D.fast T -
    X ^ 2 * r + X ^ 4 * C (2 * ℓ)

private theorem coeff_profileChartDerivative (K Y : A →ₗ[ℚ] A) (p : A[X]) (n : ℕ) :
    (profileChartDerivative K Y p).coeff n =
      K (p.coeff n) + (if 1 ≤ n then Y (p.coeff (n - 1)) else 0) := by
  simp only [profileChartDerivative, coeff_add, coeff_profilePolyMap,
    coeff_X_mul]

/-- Actual extraction of the flat residual. The angular operators annihilate the
slow-only potentials, and the mixed derivatives commute as in the flat chart. -/
theorem stationary_flat_residual_coeff_eq {N i : ℕ} (hi : i + 1 < N)
    (D : ProfileOperators A) (κ ℓ : A) (F H Gb : ℕ → A)
    (ht : ∀ j, D.time (D.slow (Gb j + H j)) = 0)
    (ha₁ : ∀ j, D.angle₁ (Gb j + H j) = 0)
    (ha₂ : ∀ j, D.angle₂ (Gb j + H j) = 0)
    (hc₁ : ∀ a, D.space₁ (D.angle₁ a) = D.angle₁ (D.space₁ a))
    (hc₂ : ∀ a, D.space₂ (D.angle₂ a) = D.angle₂ (D.space₂ a)) :
    (flatResidualPolynomial N D κ ℓ F H Gb).coeff (i + 2) =
      profileResidualCoeff D κ ℓ i F H Gb := by
  have hv (j : ℕ) (hj : j ≤ i + 1) :=
    coeff_profileVelocityPolynomial (show j < N by omega) D F H Gb
  have hT (n : ℕ) (hn : n ≤ i + 1) :
      (profileLogPolynomial N (C κ * profileVelocityPolynomial N D F H Gb)).coeff n =
        logCoeff κ (profileVelocity D F H Gb) n :=
    coeff_profileLogPolynomial (by omega) κ _ (by simp [profileVelocity])
      (fun j hj => by rw [coeff_C_mul, hv j (hj.trans hn)])
  simp only [flatResidualPolynomial, flatLinearPolynomial, profileResidualCoeff, coeff_add, coeff_sub, coeff_C_mul,
    coeff_X_mul, coeff_X_pow_mul', coeff_profilePolyMap, coeff_profileChartDerivative]
  simp only [ite_eq_left (show 1 ≤ i + 2 by omega), ite_eq_left (show 2 ≤ i + 2 by omega),
    show i + 2 - 1 = i + 1 by omega, show i + 2 - 2 = i by omega,
    ite_eq_left (show 1 ≤ i + 1 by omega), show i + 1 - 1 = i by omega,
    show i + 1 - 2 = i - 1 by omega]
  rw [hv i (by omega), hv (i + 1) (by omega), hT i (by omega), hT (i + 1) (by omega)]
  simp only [coeff_profilePolynomial, ite_eq_left (show i < N by omega),
    ite_eq_left (show i - 1 < N by omega), ite_eq_left (show i - 2 < N by omega),
    profileVelocity, profilePrincipal, profileMixed, profileLaplacian, profilePotential]
  have hm : ∀ (E : A →ₗ[ℚ] A) (a : A), E (2 * a) = 2 * E a := by
    intro E a
    rw [two_mul, map_add, two_mul]
  have hforce : (if 4 ≤ i + 2 then (C (2 * ℓ) : A[X]).coeff (i + 2 - 4) else 0) =
      if i = 2 then 2 * ℓ else 0 := by
    simp only [coeff_C]
    by_cases hi₂ : i = 2
    · subst i
      rfl
    · by_cases h : 4 ≤ i + 2
      · rw [ite_eq_left h, ite_eq_right hi₂, ite_eq_right (show i + 2 - 4 ≠ 0 by omega)]
      · rw [ite_eq_right h, ite_eq_right hi₂]
  rw [hforce]
  have htwo : algebraMap ℚ A (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num
  have ht' (j : ℕ) :
      D.time (D.slow (Gb j + H j + F j)) = D.time (D.slow (F j)) := by
    rw [map_add, map_add, ht, zero_add]
  have ha₁' (j : ℕ) : D.angle₁ (Gb j + H j + F j) = D.angle₁ (F j) := by
    rw [map_add, ha₁, zero_add]
  have ha₂' (j : ℕ) : D.angle₂ (Gb j + H j + F j) = D.angle₂ (F j) := by
    rw [map_add, ha₂, zero_add]
  have hspace₁ (j : ℕ) :
      D.angle₁ (D.space₁ (Gb j)) + D.angle₁ (D.space₁ (H j)) = 0 := by
    rw [← map_add, ← map_add, ← hc₁, ha₁, map_zero]
  have hspace₂ (j : ℕ) :
      D.angle₂ (D.space₂ (Gb j)) + D.angle₂ (D.space₂ (H j)) = 0 := by
    rw [← map_add, ← map_add, ← hc₂, ha₂, map_zero]
  have ht₂ (j : ℕ) (a : A) :
      D.time (2 * a + 2 * D.slow (Gb j + H j + F j)) =
        2 * D.time a + 2 * D.time (D.slow (F j)) := by
    rw [map_add, hm, hm, ht']
  have hlow : (2 ≤ i + 1) ↔ (1 ≤ i) := by omega
  have hind : i + 1 - 2 = i - 1 := by omega
  simp only [hlow, hind, show 1 ≤ i + 1 by omega, ite_true,
    show i + 1 - 1 = i by omega]
  by_cases h₁ : 1 ≤ i <;> by_cases h₂ : 2 ≤ i <;>
    simp only [h₁, h₂, ite_true, ite_false, ht₂, ha₁', ha₂']
  all_goals simp only [map_add, hm, map_zero, add_zero, zero_add]
  all_goals try rw [hc₁, hc₂]
  all_goals
    first
    | ring1
    | linear_combination (D.angle₁ (D.space₁ (F (i - 1))) +
        D.angle₂ (D.space₂ (F (i - 1)))) * htwo +
        algebraMap ℚ A (1 / 2 : ℚ) * (hspace₁ (i - 1) + hspace₂ (i - 1))

private noncomputable def profilePolyDerivation (D : A →ₗ[ℚ] A)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) : Derivation ℚ A[X] A[X] :=
  Derivation.mk'
    { toFun := profilePolyMap D
      map_add' := fun p q => by
        ext n
        simp only [coeff_profilePolyMap, coeff_add, map_add]
      map_smul' := fun c p => by
        ext n
        simp only [RingHom.id_apply, coeff_profilePolyMap, AddMonoidAlgebra.coeff_smul_apply,
          map_smul] }
    (fun p q => by
      change profilePolyMap D (p * q) = p * profilePolyMap D q + q * profilePolyMap D p
      rw [mul_comm q (profilePolyMap D p)]
      ext n
      simp only [coeff_profilePolyMap, coeff_add, coeff_mul, map_sum, hD, sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro a _
      exact mul_comm _ _)

private theorem profilePolyMap_mul (D : A →ₗ[ℚ] A)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (p q : A[X]) :
    profilePolyMap D (p * q) = p * profilePolyMap D q + q * profilePolyMap D p := by
  have h := (profilePolyDerivation D hD).leibniz p q
  change profilePolyMap D (p * q) = p * profilePolyMap D q + q * profilePolyMap D p at h
  exact h

private theorem profilePolyMap_C (D : A →ₗ[ℚ] A) (a : A) :
    profilePolyMap D (C a) = C (D a) := by
  ext n
  by_cases h : n = 0 <;> simp [coeff_profilePolyMap, coeff_C, h]

/-- The polynomial for `1 - (1+u)⁻¹`, through power `N-1`. -/
@[expose] noncomputable def profileReciprocalDefect (N : ℕ) (u : A[X]) : A[X] :=
  ∑ l ∈ Ico 2 (N + 1), (-1) ^ l * u ^ (l - 1)

omit [Algebra ℚ A] in
private theorem one_add_mul_profileReciprocalDefect {N : ℕ} (hN : 1 ≤ N) (u : A[X]) :
    (1 + u) * profileReciprocalDefect N u = u + (-1) ^ N * u ^ N := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  induction k with
  | zero => simp [profileReciprocalDefect]
  | succ k ih =>
    rw [profileReciprocalDefect, sum_Ico_succ_top (by omega)]
    rw [← profileReciprocalDefect, mul_add, ih (by omega)]
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, pow_succ _ (k + 1), pow_succ _ k]
    ring

omit [Algebra ℚ A] in
/-- The geometric reciprocal error is exactly a degree-`N` power of the
perturbation. In particular it vanishes in all lower degrees when `u(0)=0`. -/
theorem coeff_profileReciprocal_mul_eq_one {N i : ℕ} (hN : 1 ≤ N) (hi : i < N)
    {u : A[X]} (hu : u.coeff 0 = 0) :
    ((1 + u) * (1 - profileReciprocalDefect N u)).coeff i = (1 : A[X]).coeff i := by
  rw [mul_sub, mul_one, one_add_mul_profileReciprocalDefect hN]
  have heq : (1 + u - (u + (-1) ^ N * u ^ N) : A[X]) =
      1 - C ((-1 : A) ^ N) * u ^ N := by
    simp only [map_pow, map_neg, map_one]
    ring
  rw [heq, coeff_sub, coeff_C_mul, coeff_profile_pow,
    cauchyPowCoeff_eq_zero_of_lt hu hi, mul_zero, sub_zero]

private theorem profilePolyMap_log (D : A →ₗ[ℚ] A)
    (hD : ∀ a b, D (a * b) = a * D b + b * D a) (N : ℕ) (u : A[X]) :
    profilePolyMap D (profileLogPolynomial N u) =
      profileReciprocalDefect N u * profilePolyMap D u := by
  let d := profilePolyDerivation D hD
  change d (profileLogPolynomial N u) = profileReciprocalDefect N u * d u
  rw [profileLogPolynomial, profileReciprocalDefect, map_sum, sum_mul]
  apply sum_congr rfl
  intro l hl
  have hl' : (l : ℚ) ≠ 0 := by
    exact_mod_cast (show l ≠ 0 from Nat.ne_of_gt ((by decide : 0 < 2).trans_le (mem_Ico.mp hl).1))
  let w : ℚ := (-1 : ℚ) ^ l / (l : ℚ)
  change d (C (algebraMap ℚ A w) * u ^ l) = _
  have hw : C (algebraMap ℚ A w) = algebraMap ℚ A[X] w := rfl
  rw [hw, ← Algebra.smul_def, d.map_smul, d.leibniz_pow,
    Algebra.smul_def, nsmul_eq_mul, smul_eq_mul]
  have hw' : algebraMap ℚ A[X] w * (l : A[X]) = (-1) ^ l := by
    rw [← map_natCast (algebraMap ℚ A[X]), ← map_mul]
    dsimp [w]
    rw [div_mul_cancel₀ _ hl', map_pow, map_neg, map_one]
    simp
  rw [← mul_assoc, ← mul_assoc, hw']

/-- The polynomial stage of the unrewritten flat equation, multiplied by `ε²`.
Here `b` is `1/κ`. The reciprocal of `R = b + r` is represented by the finite
geometric expansion `κ (1 - profileReciprocalDefect N (κr))`. -/
@[expose] noncomputable def flatRationalResidualPolynomial (N : ℕ) (D : ProfileOperators A)
    (κ b ℓ : A) (F H Gb : ℕ → A) : A[X] :=
  let r := profileVelocityPolynomial N D F H Gb
  let S := profileReciprocalDefect N (C κ * r)
  flatLinearPolynomial N D F H Gb +
    C κ * S * (X ^ 2 * (profilePolyMap D.slow r - C (b ^ 2)) + X * profilePolyMap D.fast r) +
    X ^ 4 * C (2 * ℓ)

/-- The stationary-log rewrite changes only coefficients beyond the extraction range.
The slow derivative sends `κ` to one and the fast derivative sends it to zero. -/
theorem coeff_flatRationalResidualPolynomial_eq {N i : ℕ} (hi : i < N)
    (D : ProfileOperators A) (κ b ℓ : A) (F H Gb : ℕ → A)
    (hb : κ * b = 1) (hs : D.slow κ = 1) (hx : D.fast κ = 0)
    (hslow : ∀ a c, D.slow (a * c) = a * D.slow c + c * D.slow a)
    (hfast : ∀ a c, D.fast (a * c) = a * D.fast c + c * D.fast a) :
    (flatRationalResidualPolynomial N D κ b ℓ F H Gb).coeff (i + 2) =
      (flatResidualPolynomial N D κ ℓ F H Gb).coeff (i + 2) := by
  let r := profileVelocityPolynomial N D F H Gb
  let u := C κ * r
  let S := profileReciprocalDefect N u
  have hc : C κ * C b = (1 : A[X]) := by rw [← C_mul, hb, map_one]
  have hcb : C κ * C (b ^ 2) = C b := by
    rw [map_pow]
    linear_combination C b * hc
  have hr : C b * u = r := by
    dsimp [u]
    rw [← mul_assoc, mul_comm (C b) (C κ), hc, one_mul]
  have hg : S * (1 + u) = u + (-1) ^ N * u ^ N := by
    rw [mul_comm]
    exact one_add_mul_profileReciprocalDefect (by omega) u
  have hdiff : flatResidualPolynomial N D κ ℓ F H Gb =
      flatRationalResidualPolynomial N D κ b ℓ F H Gb +
        X ^ 2 * (C b * ((-1) ^ N * u ^ N)) := by
    change flatLinearPolynomial N D F H Gb +
        X ^ 2 * profilePolyMap D.slow (profileLogPolynomial N u) +
        X * profilePolyMap D.fast (profileLogPolynomial N u) - X ^ 2 * r +
        X ^ 4 * C (2 * ℓ) =
      flatLinearPolynomial N D F H Gb +
        C κ * S * (X ^ 2 * (profilePolyMap D.slow r - C (b ^ 2)) +
          X * profilePolyMap D.fast r) + X ^ 4 * C (2 * ℓ) +
        X ^ 2 * (C b * ((-1) ^ N * u ^ N))
    rw [profilePolyMap_log _ hslow, profilePolyMap_log _ hfast]
    change flatLinearPolynomial N D F H Gb +
        X ^ 2 * (S * profilePolyMap D.slow u) +
        X * (S * profilePolyMap D.fast u) - X ^ 2 * r + X ^ 4 * C (2 * ℓ) = _
    have hdslow : profilePolyMap D.slow u = C κ * profilePolyMap D.slow r + r := by
      rw [show u = C κ * r from rfl, profilePolyMap_mul _ hslow, profilePolyMap_C,
        hs, map_one, mul_one]
    have hdfast : profilePolyMap D.fast u = C κ * profilePolyMap D.fast r := by
      rw [show u = C κ * r from rfl, profilePolyMap_mul _ hfast, profilePolyMap_C,
        hx, map_zero, mul_zero, add_zero]
    rw [hdslow, hdfast]
    linear_combination (X : A[X]) ^ 2 *
      (C b * hg - S * hr + hr + S * hcb)
  have hu : u.coeff 0 = 0 := by
    rw [show u = C κ * r from rfl, coeff_C_mul,
      coeff_profileVelocityPolynomial (show 0 < N by omega)]
    simp [profileVelocity]
  have hv : (u ^ N).coeff i = 0 := by
    rw [coeff_profile_pow, cauchyPowCoeff_eq_zero_of_lt hu hi]
  rw [hdiff, coeff_add, coeff_X_pow_mul, coeff_C_mul]
  have hsign : ((-1 : A[X]) ^ N) = C ((-1 : A) ^ N) := by simp
  rw [hsign, coeff_C_mul, hv, mul_zero, mul_zero, add_zero]

/-- Extract the profile equation (3.39) from a finite polynomial expansion of the flat residual
using the geometric reciprocal. Every stage above degree `i+1` gives the same coefficient.
-/
theorem flat_residual_coeff_eq {N i : ℕ} (hi : i + 1 < N)
    (D : ProfileOperators A) (κ b ℓ : A) (F H Gb : ℕ → A)
    (hb : κ * b = 1) (hs : D.slow κ = 1) (hx : D.fast κ = 0)
    (hslow : ∀ a c, D.slow (a * c) = a * D.slow c + c * D.slow a)
    (hfast : ∀ a c, D.fast (a * c) = a * D.fast c + c * D.fast a)
    (ht : ∀ j, D.time (D.slow (Gb j + H j)) = 0)
    (ha₁ : ∀ j, D.angle₁ (Gb j + H j) = 0)
    (ha₂ : ∀ j, D.angle₂ (Gb j + H j) = 0)
    (hc₁ : ∀ a, D.space₁ (D.angle₁ a) = D.angle₁ (D.space₁ a))
    (hc₂ : ∀ a, D.space₂ (D.angle₂ a) = D.angle₂ (D.space₂ a)) :
    (flatRationalResidualPolynomial N D κ b ℓ F H Gb).coeff (i + 2) =
      profileResidualCoeff D κ ℓ i F H Gb := by
  rw [coeff_flatRationalResidualPolynomial_eq (by omega) D κ b ℓ F H Gb hb hs hx hslow hfast]
  exact stationary_flat_residual_coeff_eq hi D κ ℓ F H Gb ht ha₁ ha₂ hc₁ hc₂

/-- The stationary logarithm begins in degree two. -/
theorem logCoeff_eq_zero_of_lt_two (κ : A) (R : ℕ → A) {n : ℕ} (hn : n < 2) :
    logCoeff κ R n = 0 := by
  rw [logCoeff, Ico_eq_empty (by omega), sum_empty]

/-- The first nonzero stationary logarithm coefficient is the quadratic term. -/
theorem logCoeff_two (κ : A) (R : ℕ → A) (hR : R 0 = 0) :
    logCoeff κ R 2 = algebraMap ℚ A (1 / 2 : ℚ) * (κ * R 1) ^ 2 := by
  have hI : Ico 2 3 = {2} := by decide
  have hRange : range 3 = {0, 1, 2} := by decide
  rw [logCoeff, hI, sum_singleton, cauchyPowCoeff_succ, hRange]
  simp [hR, pow_two, add_comm]

/-- The order-zero equation is the principal equation for `F₀`. -/
theorem profileResidualCoeff_zero (D : ProfileOperators A) (κ ℓ : A) (F H Gb : ℕ → A) :
    profileResidualCoeff D κ ℓ 0 F H Gb = profilePrincipal D (F 0) := by
  simp [profileResidualCoeff, profileVelocity, logCoeff_eq_zero_of_lt_two κ _ (by decide : 0 < 2),
    logCoeff_eq_zero_of_lt_two κ _ (by decide : 0 + 1 < 2)]

/-- At order one the nonlinearity is the fast derivative of the quadratic
term in the incident velocity `2 ∂ₓ F₀`. -/
theorem profileResidualCoeff_one (D : ProfileOperators A) (κ ℓ : A) (F H Gb : ℕ → A) :
    profileResidualCoeff D κ ℓ 1 F H Gb =
      profilePrincipal D (F 1) + profileMixed D (F 0) +
        D.fast (algebraMap ℚ A (1 / 2 : ℚ) * (κ * (2 * D.fast (F 0))) ^ 2) -
          2 * D.fast (F 0) := by
  rw [profileResidualCoeff, logCoeff_two _ _ (by simp [profileVelocity])]
  simp [profileVelocity, logCoeff_eq_zero_of_lt_two κ _ (by decide : 1 < 2)]

/-- If the fast derivative annihilates the slow coordinate and satisfies Leibniz, the order-one
residual has the incident quadratic term in the form used in Section 3.5. -/
theorem profileResidualCoeff_one_eq_incident (D : ProfileOperators A) (κ ℓ : A)
    (F H Gb : ℕ → A) (hκ : D.fast κ = 0)
    (hfast : ∀ a b, D.fast (a * b) = a * D.fast b + b * D.fast a) :
    let q := 2 * D.fast (F 0)
    profileResidualCoeff D κ ℓ 1 F H Gb =
      profilePrincipal D (F 1) + profileMixed D (F 0) - q + κ ^ 2 * q * D.fast q := by
  dsimp only
  rw [profileResidualCoeff_one]
  have hscalar (r : ℚ) (a : A) :
      D.fast (algebraMap ℚ A r * a) = algebraMap ℚ A r * D.fast a := by
    simp only [← Algebra.smul_def, map_smul]
  have htwo : algebraMap ℚ A (1 / 2 : ℚ) * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul]
    norm_num
  rw [hscalar, pow_two, hfast, hfast κ, hκ, mul_zero, add_zero]
  linear_combination (κ ^ 2 * (2 * D.fast (F 0)) * D.fast (2 * D.fast (F 0))) * htwo

/-- The common radial Taylor polynomial for `κ R_b`, expressed in the formal
variable `ε` through degree `2N`. Its coefficient input is the same sequence as
in `exists_common_radial_series`. -/
@[expose] noncomputable def radialProfileTaylorPolynomial (c : ℕ → ℝ) (ℓ κ : ℝ)
    (N : ℕ) : ℝ[X] :=
  ∑ k ∈ range (N + 1), monomial (2 * k) (c k * (ℓ * κ) ^ k)

/-- Evaluation of the formal radial polynomial is the common Taylor truncation
at `L κ = ε² ℓ κ`. -/
theorem eval_radialProfileTaylorPolynomial (c : ℕ → ℝ) (ℓ κ ε : ℝ) (N : ℕ) :
    (radialProfileTaylorPolynomial c ℓ κ N).eval ε = radialTaylorValue c N (ε ^ 2 * ℓ * κ) := by
  rw [radialProfileTaylorPolynomial, radialTaylorValue, eval_finsetSum]
  apply sum_congr rfl
  intro k _
  rw [eval_monomial, pow_mul, show ε ^ 2 * ℓ * κ = ε ^ 2 * (ℓ * κ) by ring, mul_pow]
  ring

/-- The staged radial polynomial has only even coefficients, in precisely the
degrees corresponding to powers of `L`. -/
theorem coeff_radialProfileTaylorPolynomial (c : ℕ → ℝ) (ℓ κ : ℝ) {N j : ℕ}
    (hj : j / 2 ≤ N) :
    (radialProfileTaylorPolynomial c ℓ κ N).coeff j =
      if j % 2 = 0 then c (j / 2) * (ℓ * κ) ^ (j / 2) else 0 := by
  rw [radialProfileTaylorPolynomial, finsetSum_coeff]
  by_cases h : j % 2 = 0
  · rw [ite_eq_left h, sum_eq_single_of_mem (j / 2) (mem_range.mpr (by omega))]
    · rw [show 2 * (j / 2) = j by omega, coeff_monomial_same]
    · intro k _ hk
      exact coeff_monomial_of_ne _ (by omega)
  · rw [ite_eq_right h]
    exact sum_eq_zero (fun k _ => coeff_monomial_of_ne _ (by omega))

/-- The normalized radial potential coefficients obtained by integrating the common
radial ratio series. Degree `j+2 = 2k` is the integral of
`cₖ ℓᵏ κ^(k-1) / 2` from one, and odd degrees vanish. -/
@[expose] noncomputable def radialProfilePotentialCoeff (c : ℕ → ℝ) (ℓ : ℝ)
    (j : ℕ) (κ : ℝ) : ℝ :=
  if j % 2 = 0 then
    c (j / 2 + 1) * ℓ ^ (j / 2 + 1) * (κ ^ (j / 2 + 1) - 1) /
      (2 * ((j / 2 + 1 : ℕ) : ℝ))
  else 0

/-- The radial coefficient normalization is at `κ = 1`. -/
@[simp] theorem radialProfilePotentialCoeff_at_one (c : ℕ → ℝ) (ℓ : ℝ) (j : ℕ) :
    radialProfilePotentialCoeff c ℓ j 1 = 0 := by
  simp [radialProfilePotentialCoeff]

/-- Differentiating the actual radial potential coefficients recovers one half of the
corresponding common radial velocity coefficient. -/
theorem hasDerivAt_radialProfilePotentialCoeff (c : ℕ → ℝ) (ℓ : ℝ) (j : ℕ) (κ : ℝ) :
    HasDerivAt (radialProfilePotentialCoeff c ℓ j)
      (if j % 2 = 0 then c (j / 2 + 1) * ℓ ^ (j / 2 + 1) * κ ^ (j / 2) / 2 else 0) κ := by
  by_cases h : j % 2 = 0
  · let k := j / 2
    rw [show radialProfilePotentialCoeff c ℓ j = fun x =>
      c (k + 1) * ℓ ^ (k + 1) * (x ^ (k + 1) - 1) / (2 * ((k + 1 : ℕ) : ℝ)) from
        funext fun x => by simp only [radialProfilePotentialCoeff, ite_eq_left h, k],
      ite_eq_left h]
    have hp : HasDerivAt (fun x : ℝ => x ^ (k + 1) - 1)
        (((k + 1 : ℕ) : ℝ) * κ ^ k) κ := by
      simpa only [id_eq, Nat.add_sub_cancel, mul_one] using
        HasDerivAt.sub_const 1 ((hasDerivAt_id κ).fun_pow (k + 1))
    have hd := (hp.const_mul (c (k + 1) * ℓ ^ (k + 1))).div_const (2 * ((k + 1 : ℕ) : ℝ))
    convert hd using 1
    change c (k + 1) * ℓ ^ (k + 1) * κ ^ k / 2 = _
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    field_simp [hk]
  · rw [show radialProfilePotentialCoeff c ℓ j = fun _ => 0 from
      funext fun x => by simp only [radialProfilePotentialCoeff, ite_eq_right h],
      ite_eq_right h]
    exact hasDerivAt_const κ 0

/-- The derivative of the normalized radial potential recovers the corresponding
coefficient of the common radial Taylor polynomial for `κ R_b`. -/
theorem two_mul_radialProfilePotentialCoeff_deriv (c : ℕ → ℝ) (ℓ κ : ℝ) {N j : ℕ}
    (hj : (j + 2) / 2 ≤ N) :
    2 * κ * deriv (radialProfilePotentialCoeff c ℓ j) κ =
      (radialProfileTaylorPolynomial c ℓ κ N).coeff (j + 2) := by
  rw [(hasDerivAt_radialProfilePotentialCoeff c ℓ j κ).deriv,
    coeff_radialProfileTaylorPolynomial c ℓ κ hj,
    show (j + 2) / 2 = j / 2 + 1 by omega, show (j + 2) % 2 = j % 2 by omega]
  by_cases h : j % 2 = 0
  · rw [ite_eq_left h, ite_eq_left h, mul_pow, pow_succ κ]
    ring
  · simp only [ite_eq_right h, mul_zero]

/-- The first common radial coefficient gives the required slow derivative `ℓ`.
This applies to the coefficient sequence furnished by `exists_common_radial_series`. -/
theorem hasDerivAt_radialProfilePotentialCoeff_zero (c : ℕ → ℝ) (hc : c 1 = 2)
    (ℓ κ : ℝ) : HasDerivAt (radialProfilePotentialCoeff c ℓ 0) ℓ κ := by
  convert hasDerivAt_radialProfilePotentialCoeff c ℓ 0 κ using 1
  norm_num [hc]

/-- Subtracting the radial-only residual cancels all linear radial contributions
and the forcing. The logarithmic terms retain precisely their differences with
the radial logarithmic coefficients. -/
theorem profileResidualCoeff_sub_radial (D : ProfileOperators A) (κ ℓ : A)
    (F H Gb : ℕ → A) {i : ℕ} (hi : 2 ≤ i) :
    profileResidualCoeff D κ ℓ i F H Gb - profileResidualCoeff D κ ℓ i 0 0 Gb =
      profilePrincipal D (F i) + profileMixed D (F (i - 1)) +
        algebraMap ℚ A (1 / 2 : ℚ) * profileLaplacian D (H (i - 2) + F (i - 2)) +
        D.slow (logCoeff κ (profileVelocity D F H Gb) i -
          logCoeff κ (profileVelocity D 0 0 Gb) i) +
        D.fast (logCoeff κ (profileVelocity D F H Gb) (i + 1) -
          logCoeff κ (profileVelocity D 0 0 Gb) (i + 1)) -
        profileVelocity D F H 0 i := by
  simp only [profileResidualCoeff, profilePrincipal, profileMixed, profileLaplacian,
    ite_eq_left hi, ite_eq_left (show 1 ≤ i by omega), Pi.zero_apply, map_zero,
    profilePotential, map_sub, map_add, zero_add, add_zero, mul_zero]
  -- Expand just the linear velocity terms, keeping the nonlinear arguments fixed.
  have hv : profileVelocity D F H Gb i =
      profileVelocity D F H 0 i + profileVelocity D 0 0 Gb i := by
    simp only [profileVelocity, profilePotential, ite_eq_left hi,
      ite_eq_left (show 1 ≤ i by omega), Pi.zero_apply, map_zero, map_add,
      zero_add, add_zero, mul_zero]
    ring
  rw [hv]
  ring

/-- The leading radial velocity coefficient is `2ℓ`. Its contribution cancels
the order-two forcing of the radial flat equation. -/
theorem profileResidualCoeff_two_radial (D : ProfileOperators A) (κ ℓ : A)
    (Gb : ℕ → A) (hGb : D.slow (Gb 0) = ℓ)
    (hs₁ : D.space₁ (Gb 0) = 0) (hs₂ : D.space₂ (Gb 0) = 0) :
    profileResidualCoeff D κ ℓ 2 0 0 Gb = 0 := by
  have hzero (j : ℕ) (hj : j < 2) : profileVelocity D 0 0 Gb j = 0 := by
    simp [profileVelocity, Nat.not_le.mpr hj]
  have hT (n : ℕ) (hn : n ≤ 3) : logCoeff κ (profileVelocity D 0 0 Gb) n = 0 := by
    rw [logCoeff]
    apply sum_eq_zero
    intro l hl
    have hl₂ := (mem_Ico.mp hl).1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    rw [cauchyPowCoeff_succ, sum_eq_zero, mul_zero]
    intro j hj
    by_cases hj' : j < 2
    · rw [hzero j hj', mul_zero, zero_mul]
    · have hk : 0 < k := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [cauchyPowCoeff_succ, sum_eq_zero, mul_zero]
      intro t ht
      have ht' : t < 2 := by
        have := mem_range.mp ht
        omega
      rw [hzero t ht', mul_zero, zero_mul]
  simp [profileResidualCoeff, profilePrincipal, profileMixed, profileLaplacian,
    profilePotential, profileVelocity, hGb, hs₁, hs₂, hT 2 (by decide), hT 3 (by decide)]

end NLW
