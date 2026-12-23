module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The corrected outgoing energy density

Section 4.4, (4.29) and (4.30): the exact balance law of the density `A Wᵗ S W + ∑ᵥ Pᵥᵗ S Pᵥ` for
the differentiated outgoing system, with a symmetric matrix `S = I + ε K` acting on the derivative
indices, and its pointwise bounds.
-/

public section

namespace NLW

open scoped BigOperators

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- The bilinear form of a matrix acting on the derivative indices. -/
@[expose] def bootForm (S : ι → ι → ℝ) (u v : ι → ℝ) : ℝ := ∑ i, ∑ k, u i * S i k * v k

theorem bootForm_add_right (S : ι → ι → ℝ) (u v w : ι → ℝ) :
    bootForm S u (v + w) = bootForm S u v + bootForm S u w := by
  simp only [bootForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem bootForm_smul_right (S : ι → ι → ℝ) (u v : ι → ℝ) (c : ℝ) :
    bootForm S u (c • v) = c * bootForm S u v := by
  simp only [bootForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

theorem bootForm_sum_right {κ : Type*} (s : Finset κ) (S : ι → ι → ℝ) (u : ι → ℝ)
    (v : κ → ι → ℝ) : bootForm S u (∑ a ∈ s, v a) = ∑ a ∈ s, bootForm S u (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bootForm]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, bootForm_add_right, ih]

/-- A symmetric matrix gives a symmetric form. -/
theorem bootForm_comm {S : ι → ι → ℝ} (hS : ∀ i k, S i k = S k i) (u v : ι → ℝ) :
    bootForm S u v = bootForm S v u := by
  unfold bootForm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [hS k i]; ring

/-- An entry bound controls the form by the Euclidean lengths. -/
theorem abs_bootForm_le {S : ι → ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hS : ∀ i k, |S i k| ≤ c)
    (u v : ι → ℝ) :
    |bootForm S u v| ≤ (Fintype.card ι : ℝ) * c * (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2)) := by
  have hone (w : ι → ℝ) : ∑ i, |w i| ≤ √(Fintype.card ι : ℝ) * √(∑ i, w i ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ))
      (fun i ↦ |w i|)
    simpa only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] using h
  calc
    _ ≤ ∑ i, ∑ k, |u i| * c * |v k| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_))
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hS i k) (abs_nonneg _)) (abs_nonneg _)
    _ = c * ((∑ i, |u i|) * ∑ k, |v k|) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ c * ((√(Fintype.card ι : ℝ) * √(∑ i, u i ^ 2)) *
        (√(Fintype.card ι : ℝ) * √(∑ i, v i ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (hone u) (hone v)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)) hc
    _ = _ := by
      have h := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      linear_combination (c * (√(∑ i, u i ^ 2) * √(∑ i, v i ^ 2))) * h

/-- The product rule for the matrix form. -/
theorem hasDerivAt_bootForm {S : ℝ → ι → ι → ℝ} {u v : ℝ → ι → ℝ} {S' : ι → ι → ℝ}
    {u' v' : ι → ℝ} {t : ℝ} (hS : HasDerivAt S S' t) (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ bootForm (S s) (u s) (v s))
      (bootForm S' (u t) (v t) + bootForm (S t) u' (v t) + bootForm (S t) (u t) v') t := by
  have hSi (i k : ι) : HasDerivAt (fun s ↦ S s i k) (S' i k) t :=
    hasDerivAt_pi.mp (hasDerivAt_pi.mp hS i) k
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun i _ ↦
    HasDerivAt.fun_sum (u := (Finset.univ : Finset ι)) fun k _ ↦
      ((hasDerivAt_pi.mp hu i).fun_mul (hSi i k)).fun_mul (hasDerivAt_pi.mp hv k)
  refine h.congr_deriv ?_
  simp only [bootForm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- The matrix form is continuous in the matrix and both vectors. -/
theorem continuous_bootForm :
    Continuous (fun p : (ι → ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ bootForm p.1 p.2.1 p.2.2) := by
  unfold bootForm
  fun_prop

/-- The corrected density `A Wᵗ S W + ∑ᵥ Pᵥᵗ S Pᵥ` of (4.30). -/
@[expose] def bootDensity (A : ℝ) (S : ι → ι → ℝ) (W : ι → ℝ) (P : Fin 2 → ι → ℝ) : ℝ :=
  A * bootForm S W W + ∑ v, bootForm S (P v) (P v)

/-- The flux of the corrected density in the coordinate direction `j`. The components `v` of `ε ∇_ω`
are `∑ⱼ η j v Xⱼ` with constant coefficients. -/
@[expose] noncomputable def bootFlux (ε T d : ℝ) (η : Fin 2 → ℝ) (S : ι → ι → ℝ)
    (W : ι → ℝ) (P : Fin 2 → ι → ℝ) : ℝ :=
  T * bootForm S W W + d / ε * ∑ v, η v * bootForm S W (P v)

/-- The time derivative of the corrected density. -/
@[expose] def bootDensityTime (A As : ℝ) (S Ss : ι → ι → ℝ) (W Wt : ι → ℝ)
    (P Pt : Fin 2 → ι → ℝ) : ℝ :=
  As * bootForm S W W + A * (bootForm Ss W W + 2 * bootForm S W Wt) +
    ∑ v, (bootForm Ss (P v) (P v) + 2 * bootForm S (P v) (Pt v))

/-- The coordinate derivative of the corrected flux. -/
@[expose] noncomputable def bootFluxSpace (ε T dT d dd : ℝ) (η : Fin 2 → ℝ) (S DS : ι → ι → ℝ)
    (W DW : ι → ℝ) (P DP : Fin 2 → ι → ℝ) : ℝ :=
  dT * bootForm S W W + T * (bootForm DS W W + 2 * bootForm S W DW) +
    (dd / ε * ∑ v, η v * bootForm S W (P v) +
      d / ε * ∑ v, η v * (bootForm DS W (P v) + bootForm S (P v) DW + bootForm S W (DP v)))

theorem hasDerivAt_bootDensity {A : ℝ → ℝ} {S : ℝ → ι → ι → ℝ} {W : ℝ → ι → ℝ}
    {P : ℝ → Fin 2 → ι → ℝ} {As : ℝ} {Ss : ι → ι → ℝ} {Wt : ι → ℝ} {Pt : Fin 2 → ι → ℝ} {t : ℝ}
    (hsym : ∀ i k, S t i k = S t k i)
    (hA : HasDerivAt A As t) (hS : HasDerivAt S Ss t) (hW : HasDerivAt W Wt t)
    (hP : HasDerivAt P Pt t) :
    HasDerivAt (fun s ↦ bootDensity (A s) (S s) (W s) (P s))
      (bootDensityTime (A t) As (S t) Ss (W t) Wt (P t) Pt) t := by
  have h := (hA.fun_mul (hasDerivAt_bootForm hS hW hW)).fun_add
    (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun v _ ↦
      hasDerivAt_bootForm hS (hasDerivAt_pi.mp hP v) (hasDerivAt_pi.mp hP v))
  refine h.congr_deriv ?_
  unfold bootDensityTime
  simp only [bootForm_comm hsym Wt (W t), bootForm_comm hsym (Pt _) (P t _), Fin.sum_univ_two]
  ring

theorem hasDerivAt_bootFlux {ε : ℝ} {T d : ℝ → ℝ} {η : Fin 2 → ℝ} {S : ℝ → ι → ι → ℝ}
    {W : ℝ → ι → ℝ} {P : ℝ → Fin 2 → ι → ℝ} {dT dd : ℝ} {DS : ι → ι → ℝ} {DW : ι → ℝ}
    {DP : Fin 2 → ι → ℝ} {t : ℝ} (hsym : ∀ i k, S t i k = S t k i)
    (hT : HasDerivAt T dT t) (hd : HasDerivAt d dd t) (hS : HasDerivAt S DS t)
    (hW : HasDerivAt W DW t) (hP : HasDerivAt P DP t) :
    HasDerivAt (fun s ↦ bootFlux ε (T s) (d s) η (S s) (W s) (P s))
      (bootFluxSpace ε (T t) dT (d t) dd η (S t) DS (W t) DW (P t) DP) t := by
  have h := (hT.fun_mul (hasDerivAt_bootForm hS hW hW)).fun_add
    ((hd.div_const ε).fun_mul (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 2))) fun v _ ↦
      (hasDerivAt_bootForm hS hW (hasDerivAt_pi.mp hP v)).const_mul (η v)))
  refine h.congr_deriv ?_
  unfold bootFluxSpace
  simp only [bootForm_comm hsym DW, Fin.sum_univ_two]
  ring

/-- The corrected transport and reaction form. Its matrix is
`T(S) + (div T) S - S R - Rᵗ S`. -/
@[expose] def bootReactionForm (T dT : J → ℝ) (S : ι → ι → ℝ) (DS : J → ι → ι → ℝ)
    (R : ι → ι → ℝ) (W : ι → ℝ) : ℝ :=
  (∑ j, T j * bootForm (DS j) W W) + (∑ j, dT j) * bootForm S W W -
    2 * bootForm S W (fun i ↦ ∑ k, R i k * W k)

/-- The exact balance behind (4.30). The transport and reaction combine into one matrix form, the
principal cross terms form a divergence, and `m` scaled radial derivatives contribute `-2 m Aₛ`. -/
theorem boot_density_balance {ε A As d m : ℝ} {T dT dd : J → ℝ} {η : J → Fin 2 → ℝ}
    {S Ss R : ι → ι → ℝ} {DS : J → ι → ι → ℝ} {W Wt F : ι → ℝ} {DW : J → ι → ℝ}
    {P Pt H : Fin 2 → ι → ℝ} {DP : J → Fin 2 → ι → ℝ}
    (h₁ : ∀ i, A * Wt i + ∑ j, T j * DW j i + d / (2 * ε) * ∑ j, ∑ v, η j v * DP j v i +
      (m * As * W i + ∑ k, R i k * W k) = F i)
    (h₂ : ∀ v i, Pt v i + d / (2 * ε) * ∑ j, η j v * DW j i = H v i) :
    bootDensityTime A As S Ss W Wt P Pt +
        ∑ j, bootFluxSpace ε (T j) (dT j) d (dd j) (η j) S (DS j) W (DW j) P (DP j) =
      (1 - 2 * m) * (As * bootForm S W W) + bootReactionForm T dT S DS R W +
        (A * bootForm Ss W W + ∑ v, bootForm Ss (P v) (P v)) +
        ∑ j, ∑ v, η j v * (dd j / ε * bootForm S W (P v) + d / ε * bootForm (DS j) W (P v)) +
        2 * (bootForm S W F + ∑ v, bootForm S (P v) (H v)) := by
  have hF : F = A • Wt + ∑ j, T j • DW j + (d / (2 * ε)) • ∑ j, ∑ v, η j v • DP j v +
      ((m * As) • W + fun i ↦ ∑ k, R i k * W k) := by
    funext i
    rw [← h₁ i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have hH (v : Fin 2) : H v = Pt v + (d / (2 * ε)) • ∑ j, η j v • DW j := by
    funext i
    rw [← h₂ v i]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have e₁ : bootForm S W F = A * bootForm S W Wt + ∑ j, T j * bootForm S W (DW j) +
      d / (2 * ε) * ∑ j, ∑ v, η j v * bootForm S W (DP j v) +
      (m * As * bootForm S W W + bootForm S W (fun i ↦ ∑ k, R i k * W k)) := by
    rw [hF]
    simp only [bootForm_add_right, bootForm_smul_right, bootForm_sum_right]
  have e₂ (v : Fin 2) : bootForm S (P v) (H v) = bootForm S (P v) (Pt v) +
      d / (2 * ε) * ∑ j, η j v * bootForm S (P v) (DW j) := by
    rw [hH v]
    simp only [bootForm_add_right, bootForm_smul_right, bootForm_sum_right]
  have hhalf : 2 * (d / (2 * ε)) = d / ε := by
    rw [← mul_div_assoc]
    exact mul_div_mul_left d ε two_ne_zero
  have key : (∑ j, bootFluxSpace ε (T j) (dT j) d (dd j) (η j) S (DS j) W (DW j) P (DP j)) =
      (∑ j, T j * bootForm (DS j) W W) + (∑ j, dT j) * bootForm S W W +
        2 * (∑ j, T j * bootForm S W (DW j)) +
        (∑ j, ∑ v, η j v * (dd j / ε * bootForm S W (P v) + d / ε * bootForm (DS j) W (P v))) +
        d / ε * (∑ j, ∑ v, η j v * bootForm S (P v) (DW j)) +
        d / ε * (∑ j, ∑ v, η j v * bootForm S W (DP j v)) := by
    simp only [Finset.sum_mul, Finset.mul_sum (s := (Finset.univ : Finset J)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [bootFluxSpace, Fin.sum_univ_two]
    ring
  have hswap : (∑ v, ∑ j, η j v * bootForm S (P v) (DW j)) =
      ∑ j, ∑ v, η j v * bootForm S (P v) (DW j) := Finset.sum_comm
  have e₃ : (∑ v, bootForm S (P v) (H v)) = (∑ v, bootForm S (P v) (Pt v)) +
      d / (2 * ε) * ∑ j, ∑ v, η j v * bootForm S (P v) (DW j) := by
    rw [← hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ ↦ e₂ v
  have e₄ : (∑ v, (bootForm Ss (P v) (P v) + 2 * bootForm S (P v) (Pt v))) =
      (∑ v, bootForm Ss (P v) (P v)) + 2 * ∑ v, bootForm S (P v) (Pt v) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [key, e₁, e₃, bootDensityTime, bootReactionForm, e₄, ← hhalf]
  ring

end NLW
