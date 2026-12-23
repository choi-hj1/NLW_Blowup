module

public import NLW.Radial.JoinedHighOrderCloseWords
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! # The commuted equations on the outer interval

Section 5.5. The operator `L_x` of (5.3) and the regularized large perturbation of (5.37) are
written on a commutative algebra of smooth functions with the derivation `∂_x` and a finite family
`Y` containing the two torus derivatives and the scaled rotations. The module gives the exact
commutators of `L_x` with the words `Y^b`, with `∂_x^l` and with the radial cutoff `θ^l`, and the
equation solved for the term `P_b ∂_x Z_l` which is used for (5.46).
-/

public section

open Finset

namespace NLW

/-- Smooth functions on the outer interval with their derivations, the radial coefficients of (5.3),
the coefficient `P₁`, the average `Π_τ` and the cutoff `θ`. The time derivative `D₀` and the
Laplacian `Δ_*` are combinations of the letters and of their squares. All letters annihilate radial
functions, and `Π_τ` commutes with every derivation. -/
structure JoinedOuterCalculus (J A : Type*) [Fintype J] [CommRing A] [Algebra ℝ A] where
  /-- the radial derivative -/
  dx : Derivation ℝ A A
  /-- the torus derivatives and the scaled rotations -/
  Y : J → Derivation ℝ A A
  /-- the coefficients of `D₀` -/
  time : J → ℝ
  /-- the coefficients of `Δ_*` -/
  rot : J → ℝ
  /-- the average `Π_τ` -/
  av : A →ₗ[ℝ] A
  /-- the coefficient `√k` -/
  k : ℝ
  /-- the coefficient `ε B_b` -/
  e : ℝ
  /-- the principal coefficient `P_b` -/
  P : A
  /-- the angular coefficient `b_J` -/
  b : A
  /-- the potential `q_b` -/
  q : A
  /-- the large perturbation `P₁` -/
  P₁ : A
  /-- the cutoff in (5.42) -/
  θ : A
  dx_Y : ∀ j a, dx (Y j a) = Y j (dx a)
  Y_time : ∀ j a, Y j (∑ i, time i • Y i a) = ∑ i, time i • Y i (Y j a)
  Y_lap : ∀ j a, Y j (∑ i, rot i • Y i (Y i a)) = ∑ i, rot i • Y i (Y i (Y j a))
  dx_av : ∀ a, dx (av a) = av (dx a)
  Y_av : ∀ j a, Y j (av a) = av (Y j a)
  Y_P : ∀ j, Y j P = 0
  Y_b : ∀ j, Y j b = 0
  Y_q : ∀ j, Y j q = 0
  Y_θ : ∀ j, Y j θ = 0

namespace JoinedOuterCalculus

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A] (d : JoinedOuterCalculus J A)

/-- The power `∂_x^l`. -/
noncomputable abbrev D (l : ℕ) : A →ₗ[ℝ] A := derivationPower d.dx l

/-- The word `Y^b`. -/
noncomputable abbrev W (b : List J) : A →ₗ[ℝ] A := derivationWord d.Y b

/-- The time derivative `D₀`. -/
@[expose] noncomputable def D₀ : A →ₗ[ℝ] A := ∑ i, d.time i • (d.Y i).toLinearMap

/-- The angular Laplacian `Δ_*`. -/
@[expose] noncomputable def lap : A →ₗ[ℝ] A :=
  ∑ i, d.rot i • ((d.Y i).toLinearMap ∘ₗ (d.Y i).toLinearMap)

theorem D₀_apply (a : A) : d.D₀ a = ∑ i, d.time i • d.Y i a := by
  simp [D₀]

theorem lap_apply (a : A) : d.lap a = ∑ i, d.rot i • d.Y i (d.Y i a) := by
  simp [lap]

/-- The unperturbed operator `L_x` of (5.3). -/
@[expose] noncomputable def L (F : A) : A :=
  d.dx (d.P * d.dx F) + d.k • d.D₀ (d.dx F) - d.e • d.dx F +
    (1 / 4 : ℝ) • (d.b * d.lap F) - d.q * F

/-- The regularized large perturbation of (5.37), applied to `F`, with the additional term of (5.39)
with coefficient `j`. -/
@[expose] noncomputable def T (j : ℕ) (F : A) : A :=
  d.dx (d.av (d.P₁ * d.av (d.dx F))) + j • d.av (d.dx d.P₁ * d.av (d.dx F))

/-- The commuted field `F_{l,b} = θ^l ∂_x^l Y^b F` of (5.42). -/
@[expose] noncomputable def field (F : A) (l : ℕ) (b : List J) : A :=
  d.θ ^ l * d.D l (d.W b F)

theorem D_Y (l : ℕ) (j : J) (a : A) : d.D l (d.Y j a) = d.Y j (d.D l a) :=
  derivationPower_comm (f := (d.Y j).toLinearMap) (d.dx_Y j) l a

theorem dx_W (b : List J) (a : A) : d.W b (d.dx a) = d.dx (d.W b a) :=
  derivationWord_comm (f := d.dx.toLinearMap) (fun j a => (d.dx_Y j a).symm) b a

theorem D_W (l : ℕ) (b : List J) (a : A) : d.W b (d.D l a) = d.D l (d.W b a) :=
  derivationWord_comm (fun j a => (d.D_Y l j a).symm) b a

theorem D_av (l : ℕ) (a : A) : d.D l (d.av a) = d.av (d.D l a) :=
  derivationPower_comm d.dx_av l a

theorem W_av (b : List J) (a : A) : d.W b (d.av a) = d.av (d.W b a) :=
  derivationWord_comm d.Y_av b a

theorem dx_D₀ (a : A) : d.dx (d.D₀ a) = d.D₀ (d.dx a) := by
  simp only [D₀_apply, map_sum, Derivation.map_smul, d.dx_Y]

theorem dx_lap (a : A) : d.dx (d.lap a) = d.lap (d.dx a) := by
  simp only [lap_apply, map_sum, Derivation.map_smul, d.dx_Y]

theorem D_D₀ (l : ℕ) (a : A) : d.D l (d.D₀ a) = d.D₀ (d.D l a) :=
  derivationPower_comm d.dx_D₀ l a

theorem D_lap (l : ℕ) (a : A) : d.D l (d.lap a) = d.lap (d.D l a) :=
  derivationPower_comm d.dx_lap l a

theorem W_D₀ (b : List J) (a : A) : d.W b (d.D₀ a) = d.D₀ (d.W b a) :=
  derivationWord_comm (fun j a => by simpa only [D₀_apply] using d.Y_time j a) b a

theorem W_lap (b : List J) (a : A) : d.W b (d.lap a) = d.lap (d.W b a) :=
  derivationWord_comm (fun j a => by simpa only [lap_apply] using d.Y_lap j a) b a

/-- Radial functions remain annihilated by the letters after `∂_x`. -/
theorem Y_dx {p : A} (hp : ∀ j, d.Y j p = 0) (j : J) : d.Y j (d.dx p) = 0 := by
  rw [← d.dx_Y, hp, map_zero]

theorem Y_pow {p : A} (hp : ∀ j, d.Y j p = 0) (n : ℕ) (j : J) : d.Y j (p ^ n) = 0 := by
  rw [Derivation.leibniz_pow, hp, smul_zero, smul_zero]

theorem D₀_mul {p : A} (hp : ∀ j, d.Y j p = 0) (v : A) : d.D₀ (p * v) = p * d.D₀ v := by
  simp only [D₀_apply, Derivation.leibniz, hp, mul_zero, add_zero, smul_eq_mul, mul_sum,
    mul_smul_comm]

theorem lap_mul {p : A} (hp : ∀ j, d.Y j p = 0) (v : A) : d.lap (p * v) = p * d.lap v := by
  simp only [lap_apply, Derivation.leibniz, hp, mul_zero, add_zero, smul_eq_mul, mul_sum,
    mul_smul_comm]

/-- Section 5.5: pure tangential derivatives commute exactly with the unperturbed operator. -/
theorem W_L (b : List J) (F : A) : d.W b (d.L F) = d.L (d.W b F) := by
  simp only [L, map_add, map_sub, map_smul, d.dx_W, derivationWord_const_mul d.Y_P,
    derivationWord_const_mul d.Y_b, derivationWord_const_mul d.Y_q, d.W_D₀, d.W_lap]

/-- Section 5.5: the commutator of `∂_x^{r+1}` with the unperturbed operator. The first term is the
radial term with coefficient `l ∂_x P_b`. The others have lower total order, except for the
derivatives of the angular coefficient. -/
theorem D_succ_L (r : ℕ) (v : A) :
    d.D (r + 1) (d.L v) = d.L (d.D (r + 1) v) + (r + 1) • (d.dx d.P * d.D (r + 2) v) +
      ∑ z ∈ antidiagonal r, (r + 2).choose (z.1 + 2) •
        (d.D (z.1 + 2) d.P * d.D (z.2 + 1) v) +
      (1 / 4 : ℝ) • ∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
        (d.D (z.1 + 1) d.b * d.lap (d.D z.2 v)) -
      ∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
        (d.D (z.1 + 1) d.q * d.D z.2 v) := by
  have h₁ : d.D (r + 1) (d.dx (d.P * d.dx v)) =
      d.dx (d.P * d.dx (d.D (r + 1) v)) + (r + 1) • (d.dx d.P * d.D (r + 2) v) +
        ∑ z ∈ antidiagonal r, (r + 2).choose (z.1 + 2) •
          (d.D (z.1 + 2) d.P * d.D (z.2 + 1) v) := by
    rw [← derivationPower_succ', derivationPower_mul_succ_succ, Derivation.leibniz]
    simp only [← derivationPower_succ', ← derivationPower_succ, smul_eq_mul]
    rw [show (r + 2) • (d.dx d.P * d.D (r + 2) v) = d.D (r + 2) v * d.dx d.P +
      (r + 1) • (d.dx d.P * d.D (r + 2) v) by rw [succ_nsmul' _ (r + 1), mul_comm]]
    abel
  have h₂ : d.D (r + 1) (d.D₀ (d.dx v)) = d.D₀ (d.dx (d.D (r + 1) v)) := by
    rw [d.D_D₀, ← derivationPower_succ', derivationPower_succ]
  have h₃ : d.D (r + 1) (d.dx v) = d.dx (d.D (r + 1) v) := by
    rw [← derivationPower_succ', derivationPower_succ]
  simp only [L, map_add, map_sub, map_smul, h₁, h₂, h₃, derivationPower_mul_succ, d.D_lap]
  module

/-- Section 5.5, (5.46): the commutator of `L_x` with a radial cutoff `t`. The first term is the one
displayed in (5.46). -/
theorem mul_L {t : A} (ht : ∀ j, d.Y j t = 0) (Z : A) :
    t * d.L Z = d.L (t * Z) - (2 * (d.dx t * (d.P * d.dx Z)) + d.k • (d.dx t * d.D₀ Z) +
      d.P * (d.dx (d.dx t) * Z) + d.dx d.P * (d.dx t * Z) - d.e • (d.dx t * Z)) := by
  have h₁ := d.D₀_mul (d.Y_dx ht) Z
  have h₂ : d.D₀ (d.dx (t * Z)) = t * d.D₀ (d.dx Z) + d.dx t * d.D₀ Z := by
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, mul_comm Z, h₁, d.D₀_mul ht]
  rw [L, L, h₂]
  simp only [Derivation.leibniz, map_add, smul_eq_mul, d.lap_mul ht, Algebra.smul_def]
  ring

/-- Section 5.5, (5.46): the equation differentiated `r` times and solved for the principal radial
term. The right side has the source, the terms `D₀ ∂_x^{r+1}` and `Δ_* ∂_x^r`, and lower orders. -/
theorem P_mul_D (r : ℕ) (v : A) :
    d.P * d.D (r + 2) v = d.D r (d.L v) -
      ∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
        (d.D (z.1 + 1) d.P * d.D (z.2 + 1) v) -
      d.k • d.D₀ (d.D (r + 1) v) + d.e • d.D (r + 1) v -
      (1 / 4 : ℝ) • ∑ z ∈ antidiagonal r, r.choose z.1 •
        (d.D z.1 d.b * d.lap (d.D z.2 v)) +
      ∑ z ∈ antidiagonal r, r.choose z.1 • (d.D z.1 d.q * d.D z.2 v) := by
  have h₁ : d.D r (d.dx (d.P * d.dx v)) = d.P * d.D (r + 2) v +
      ∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
        (d.D (z.1 + 1) d.P * d.D (z.2 + 1) v) := by
    rw [← derivationPower_succ', derivationPower_mul_succ]
    simp only [← derivationPower_succ']
  simp only [L, map_add, map_sub, map_smul, h₁, derivationPower_mul, d.D_D₀, d.D_lap,
    ← derivationPower_succ']
  module

/-- The derivative of a power of the cutoff. -/
theorem dx_θ_pow (r : ℕ) :
    d.dx (d.θ ^ (r + 1)) = (r + 1 : ℕ) • (d.θ ^ r * d.dx d.θ) := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul]

/-- The radial derivative of a commuted field. -/
theorem dx_field_succ (F : A) (r : ℕ) (b : List J) :
    d.dx (d.field F (r + 1) b) = d.θ ^ (r + 1) * d.D (r + 2) (d.W b F) +
      (r + 1 : ℕ) • (d.dx d.θ * (d.θ ^ r * d.D (r + 1) (d.W b F))) := by
  rw [field, Derivation.leibniz, d.dx_θ_pow, ← derivationPower_succ, smul_eq_mul, smul_eq_mul,
    mul_smul_comm]
  congr 2
  ring

end JoinedOuterCalculus

end NLW
