module

public import NLW.Radial.JoinedHighOrderCloseAbsorb
public import NLW.Radial.JoinedHighOrderCloseOuter
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted bounds for the commuted fields

Section 5.5. For a weighted `L²` seminorm `N` on the outer interval, this module lists the
coefficient bounds used in the commuted equations and derives the bounds of the fields `θ^i
∂_x^{i+1} Y^c F` by the energies of `F_{i,c}` and lower orders.
-/

public section

open Finset

namespace NLW

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]

/-- The sum of the energies over the words of length `k`. -/
@[expose] noncomputable def joinedWordSum (B : ℕ → List J → ℝ) (l k : ℕ) : ℝ :=
  ∑ b : Fin k → J, B l (List.ofFn b)

theorem joinedWordSum_nonneg {B : ℕ → List J → ℝ} (hB : ∀ l b, 0 ≤ B l b) (l k : ℕ) :
    0 ≤ joinedWordSum B l k :=
  sum_nonneg fun _ _ => hB _ _

theorem le_joinedWordSum {B : ℕ → List J → ℝ} (hB : ∀ l b, 0 ≤ B l b) (l : ℕ) (b : List J) :
    B l b ≤ joinedWordSum B l b.length := by
  have h := single_le_sum (f := fun c : Fin b.length → J => B l (List.ofFn c))
    (fun _ _ => hB _ _) (mem_univ b.get)
  rw [List.ofFn_get] at h
  exact h

/-- Section 5.5: the coefficient bounds for the commuted equations in a weighted seminorm `N`. The
numbers are `σθ = O(ε / K)` for the cutoff, `β = O(ε^∞)` for the derivatives of `b_J`, `ν =
λ^{-1/2}` for the angular gradient, `ε₁ = O(ε)` for the large perturbation and `σ = o(ε)`. The bound
`M₀` is numerical. It applies to the coefficients of the terms of the highest order. The bound `M`
is polynomial in `ε⁻¹` and applies to the terms of lower order. The last four conditions express
that `θ = 1` on a neighborhood of the support of `P₁` containing the enlargement by the averages. -/
structure JoinedOuterCalculus.Bounds (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A)
    (m : ℕ) (σ σθ β ν M₀ M ε₁ : ℝ) : Prop where
  σ_nonneg : 0 ≤ σ
  σ_le_one : σ ≤ 1
  σθ_nonneg : 0 ≤ σθ
  β_nonneg : 0 ≤ β
  one_le_ν : 1 ≤ ν
  one_le_M₀ : 1 ≤ M₀
  one_le_M : 1 ≤ M
  ε₁_nonneg : 0 ≤ ε₁
  ε₁_le_one : ε₁ ≤ 1
  mσθ : (m : ℝ) * σθ ≤ 1
  σθν : σθ * ν ≤ σ
  βν : β * ν ≤ σ
  θ_le : ∀ v, N (d.θ * v) ≤ N v
  dθ : ∀ v, N (d.dx d.θ * v) ≤ σθ * N v
  ddθ : ∀ v, N (d.dx (d.dx d.θ) * v) ≤ M * N v
  dθ_sq : ∀ v, N (d.dx d.θ ^ 2 * v) ≤ M * N (d.θ * v)
  P_le : ∀ v, N (d.P * v) ≤ M * N v
  dP : ∀ v, N (d.dx d.P * v) ≤ σ * N v
  DP : ∀ i, 1 ≤ i → i ≤ m + 1 → ∀ v, N (d.D i d.P * v) ≤ M * N v
  Db : ∀ i ≤ m, ∀ v, N (d.D i d.b * v) ≤ M₀ * N v
  Db_small : ∀ i, 1 ≤ i → i ≤ m → ∀ v, N (d.D i d.b * v) ≤ β * N v
  Dq : ∀ i ≤ m, ∀ v, N (d.D i d.q * v) ≤ M * N v
  k_le : |d.k| ≤ M₀
  e_le : |d.e| ≤ M
  time_le : ∑ i, |d.time i| ≤ M₀
  rot_le : ∑ i, |d.rot i| ≤ M₀
  large : ∀ (a : List J) (i : ℕ), a.length + i ≤ m + 1 → ∀ v l,
    N (d.av (d.D i (d.W a d.P₁) * d.av v)) ≤ ε₁ * N (d.θ ^ l * v)
  av_θ : ∀ (a : List J) (i : ℕ) v,
    d.θ * d.av (d.D i (d.W a d.P₁) * v) = d.av (d.D i (d.W a d.P₁) * v)
  large_θ : ∀ (a : List J) (i : ℕ) v,
    d.av (d.D i (d.W a d.P₁) * d.av (d.θ * v)) = d.av (d.D i (d.W a d.P₁) * d.av v)
  large_dθ : ∀ (a : List J) (i : ℕ) v,
    d.av (d.D i (d.W a d.P₁) * d.av (d.dx d.θ * v)) = 0

/-- The energies `B l b` control the commuted fields `F_{l,b}` as in (5.19): the radial derivative,
the angular gradient at `l = 0` with the loss `ν = λ^{-1/2}`, and the field itself by integration
from `x_-`. -/
structure JoinedOuterCalculus.EnergyBounds (d : JoinedOuterCalculus J A) (N : Seminorm ℝ A)
    (F : A) (B : ℕ → List J → ℝ) (ν M : ℝ) : Prop where
  nonneg : ∀ l b, 0 ≤ B l b
  dx_field : ∀ l b, N (d.dx (d.field F l b)) ≤ B l b
  angular : ∀ j b, d.rot j ≠ 0 → N (d.Y j (d.W b F)) ≤ ν * B 0 b
  value : ∀ b, N (d.W b F) ≤ M * B 0 b

section Seminorm

theorem joinedSeminorm_sum_le (N : Seminorm ℝ A) {ι : Type*} (s : Finset ι) (f : ι → A) :
    N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) :=
  le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) s f

theorem joinedSeminorm_nsmul (N : Seminorm ℝ A) (n : ℕ) (x : A) : N (n • x) = n * N x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, Real.norm_natCast]

/-- A sum over an antidiagonal with coefficients bounded by a power of two. -/
theorem joinedSeminorm_sum_choose_le (N : Seminorm ℝ A) (r e : ℕ) (c : ℕ × ℕ → ℕ)
    (hc : ∀ z, c z ≤ 2 ^ e) (w : ℕ × ℕ → A) {X : ℝ} (h : ∀ z ∈ antidiagonal r, N (w z) ≤ X) :
    N (∑ z ∈ antidiagonal r, c z • w z) ≤ (r + 1) * 2 ^ e * X := by
  calc
    _ ≤ ∑ z ∈ antidiagonal r, N (c z • w z) := joinedSeminorm_sum_le N _ _
    _ ≤ ∑ _z ∈ antidiagonal r, 2 ^ e * X := by
      refine sum_le_sum fun z hz => ?_
      rw [joinedSeminorm_nsmul]
      exact mul_le_mul (by exact_mod_cast hc z) (h z hz) (apply_nonneg N _) (by positivity)
    _ = _ := by
      rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul]
      push_cast
      ring

end Seminorm

namespace JoinedOuterCalculus

variable {d : JoinedOuterCalculus J A} {N : Seminorm ℝ A} {m : ℕ} {σ σθ β ν M₀ M ε₁ : ℝ}
  {F : A} {B : ℕ → List J → ℝ}

local notation "Low" => joinedLowSum (joinedWordSum B)

theorem Bounds.σθ_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁) : σθ ≤ σ :=
  (le_mul_of_one_le_right h.σθ_nonneg h.one_le_ν).trans h.σθν

/-- Higher powers of the cutoff do not increase the seminorm. -/
theorem Bounds.θ_pow_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁) {i j : ℕ} (hij : i ≤ j) (v : A) :
    N (d.θ ^ j * v) ≤ N (d.θ ^ i * v) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [pow_succ', mul_assoc]
    exact (h.θ_le _).trans ih

theorem EnergyBounds.sum_nonneg (hB : d.EnergyBounds N F B ν M) (l k : ℕ) :
    0 ≤ joinedWordSum B l k :=
  joinedWordSum_nonneg hB.nonneg l k

theorem EnergyBounds.low_nonneg (hB : d.EnergyBounds N F B ν M) (n : ℕ) : 0 ≤ Low n :=
  joinedLowSum_nonneg hB.sum_nonneg n

theorem EnergyBounds.low_mono (hB : d.EnergyBounds N F B ν M) {i j : ℕ} (hij : i ≤ j) :
    Low i ≤ Low j :=
  joinedLowSum_mono hB.sum_nonneg hij

/-- An energy is bounded by the sum through its order. -/
theorem EnergyBounds.le_low (hB : d.EnergyBounds N F B ν M) (l : ℕ) (b : List J) :
    B l b ≤ Low (l + b.length + 1) := by
  rw [joinedLowSum_succ]
  exact ((le_joinedWordSum hB.nonneg l b).trans (le_joinedOrderSum hB.sum_nonneg _ _)).trans
    (le_add_of_nonneg_left (hB.low_nonneg _))

/-- Section 5.5, after (5.46): `θ^i ∂_x^i Y^c U` is `∂_x F_{i,c}` up to the derivative of the
cutoff, which has lower order. -/
theorem Bounds.radial_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (hB : d.EnergyBounds N F B ν M)
    (c : List J) {i : ℕ} (hi : i ≤ m) :
    N (d.θ ^ i * d.D (i + 1) (d.W c F)) ≤ B i c + Low (i + c.length) := by
  induction i with
  | zero =>
    have h₁ := hB.dx_field 0 c
    rw [field, pow_zero, one_mul, derivationPower_zero] at h₁
    rw [pow_zero, one_mul, derivationPower_one]
    exact h₁.trans (le_add_of_nonneg_right (hB.low_nonneg _))
  | succ i ih =>
    have h₁ : d.θ ^ (i + 1) * d.D (i + 1 + 1) (d.W c F) = d.dx (d.field F (i + 1) c) -
        (i + 1 : ℕ) • (d.dx d.θ * (d.θ ^ i * d.D (i + 1) (d.W c F))) := by
      rw [dx_field_succ]
      abel
    have h₂ : ((i + 1 : ℕ) : ℝ) * σθ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.σθ_nonneg).trans h.mσθ
    have h₃ := ih (by omega)
    have h₄ : N ((i + 1 : ℕ) • (d.dx d.θ * (d.θ ^ i * d.D (i + 1) (d.W c F)))) ≤
        N (d.θ ^ i * d.D (i + 1) (d.W c F)) := by
      rw [joinedSeminorm_nsmul]
      calc
        _ ≤ ((i + 1 : ℕ) : ℝ) * (σθ * N (d.θ ^ i * d.D (i + 1) (d.W c F))) :=
          mul_le_mul_of_nonneg_left (h.dθ _) (Nat.cast_nonneg _)
        _ = (((i + 1 : ℕ) : ℝ) * σθ) * N (d.θ ^ i * d.D (i + 1) (d.W c F)) := by ring
        _ ≤ _ := mul_le_of_le_one_left (apply_nonneg N _) h₂
    have h₅ := (le_joinedWordSum hB.nonneg i c).trans (le_joinedOrderSum hB.sum_nonneg i c.length)
    rw [h₁, show i + 1 + c.length = i + c.length + 1 by omega, joinedLowSum_succ]
    have h₆ := map_sub_le_add N (d.dx (d.field F (i + 1) c))
      ((i + 1 : ℕ) • (d.dx d.θ * (d.θ ^ i * d.D (i + 1) (d.W c F))))
    have h₇ := hB.dx_field (i + 1) c
    linarith

/-- The radial derivatives of total order `i + |c| < n` have lower order. -/
theorem Bounds.radial_le_low (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (hB : d.EnergyBounds N F B ν M)
    (c : List J) {i n : ℕ} (hi : i ≤ m) (hn : i + c.length + 1 ≤ n) :
    N (d.θ ^ i * d.D (i + 1) (d.W c F)) ≤ Low n := by
  have h₁ := (le_joinedWordSum hB.nonneg i c).trans (le_joinedOrderSum hB.sum_nonneg i c.length)
  have h₂ := h.radial_le hB c hi
  have h₃ := hB.low_mono hn
  rw [joinedLowSum_succ] at h₃
  linarith

/-- The undifferentiated fields, with one radial derivative supplied by the
energy when there is one and by integration from `x_-` otherwise. -/
theorem Bounds.value_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (hB : d.EnergyBounds N F B ν M)
    (c : List J) {i n : ℕ} (hi : i ≤ m) (hn : i + c.length + 1 ≤ n) :
    N (d.θ ^ i * d.D i (d.W c F)) ≤ M * Low n := by
  have hM₀ : 0 ≤ M := zero_le_one.trans h.one_le_M
  cases i with
  | zero =>
    rw [pow_zero, one_mul, derivationPower_zero]
    exact (hB.value c).trans (mul_le_mul_of_nonneg_left
      ((hB.le_low 0 c).trans (hB.low_mono hn)) hM₀)
  | succ i =>
    have h₁ := h.radial_le_low hB c (i := i) (n := n) (by omega) (by omega)
    exact (h.θ_pow_le (Nat.le_succ i) _).trans (h₁.trans
      (le_mul_of_one_le_left (hB.low_nonneg n) h.one_le_M))

/-- Section 5.5, after (5.46): the term `D₀ ∂_x^r Y^b U` (`D₀` is `∂_Ω` in the paper) is controlled
with one extra time derivative. -/
theorem Bounds.time_deriv_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (hB : d.EnergyBounds N F B ν M)
    (c : List J) {i n : ℕ} (hi : i ≤ m) (hn : i + c.length + 2 ≤ n) :
    N (d.θ ^ i * d.D₀ (d.D (i + 1) (d.W c F))) ≤ M₀ * Low n := by
  rw [D₀_apply, mul_sum]
  calc
    _ ≤ ∑ j, N (d.θ ^ i * d.time j • d.Y j (d.D (i + 1) (d.W c F))) :=
      joinedSeminorm_sum_le N _ _
    _ ≤ ∑ j, |d.time j| * Low n := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_smul_comm, map_smul_eq_mul, Real.norm_eq_abs, ← d.D_Y, ← derivationWord_cons]
      exact mul_le_mul_of_nonneg_left (h.radial_le_low hB (j :: c) hi
        (by rw [List.length_cons]; omega)) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right h.time_le (hB.low_nonneg n)

/-- Section 5.5, after (5.46): the angular Laplacian of `∂_x^i Y^b F`. For `i ≥ 1` one radial
derivative is supplied by the energy. For `i = 0` the angular gradient of the field with one extra
angular derivative is used, at the cost `ν`. -/
theorem Bounds.lap_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (hB : d.EnergyBounds N F B ν M)
    (c : List J) {i n : ℕ} (hi : i ≤ m) (hn : i + c.length + 2 ≤ n) :
    N (d.θ ^ i * d.lap (d.D i (d.W c F))) ≤ M₀ * (ν * Low n) := by
  have hL := hB.low_nonneg n
  have hν₀ : 0 ≤ ν := zero_le_one.trans h.one_le_ν
  rw [lap_apply, mul_sum]
  calc
    _ ≤ ∑ j, N (d.θ ^ i * d.rot j • d.Y j (d.Y j (d.D i (d.W c F)))) :=
      joinedSeminorm_sum_le N _ _
    _ ≤ ∑ j, |d.rot j| * (ν * Low n) := by
      refine sum_le_sum fun j _ => ?_
      rw [mul_smul_comm, map_smul_eq_mul, Real.norm_eq_abs]
      by_cases hj : d.rot j = 0
      · simp [hj]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      cases i with
      | zero =>
        rw [pow_zero, one_mul, derivationPower_zero, ← derivationWord_cons d.Y j c]
        exact (hB.angular j (j :: c) hj).trans (mul_le_mul_of_nonneg_left
          ((hB.le_low 0 (j :: c)).trans (hB.low_mono (by rw [List.length_cons]; omega))) hν₀)
      | succ i =>
        rw [← d.D_Y, ← d.D_Y, ← derivationWord_cons, ← derivationWord_cons]
        have h₁ := h.radial_le_low hB (j :: j :: c) (i := i) (n := n) (by omega)
          (by simp only [List.length_cons]; omega)
        exact (h.θ_pow_le (Nat.le_succ i) _).trans
          (h₁.trans (le_mul_of_one_le_left hL h.one_le_ν))
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right h.rot_le (mul_nonneg hν₀ hL)

end JoinedOuterCalculus

end NLW
