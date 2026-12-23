module

public import NLW.Radial.JoinedHighOrderCloseWords
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives at one point and the count of derivatives in a product

Proposition 5.8, (5.43). The derivatives of order at most `n` of a function along finitely many
fields are measured at one point by the recursive sum `smallJet`. The product of a function with at
most `i` derivatives and a function with at most `j` derivatives, `i + j ≤ n`, bounds the
derivatives of order `n` of the product. A composition with a map of bounded derivatives has its
derivatives of order at most `n` bounded by those of the function at the image point.
-/

public section

open Finset

namespace NLW

variable {A I : Type*} [CommRing A] [Algebra ℝ A] [Fintype I]

/-- The sum of `p` over the derivatives of order at most `n` along the fields `D`. -/
@[expose] noncomputable def smallJet (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) : ℕ → A → ℝ
  | 0, f => p f
  | n + 1, f => p f + ∑ i, smallJet p D n (D i f)

variable (p : Seminorm ℝ A) (D : I → Derivation ℝ A A)

theorem smallJet_nonneg (n : ℕ) (f : A) : 0 ≤ smallJet p D n f := by
  induction n generalizing f with
  | zero => exact apply_nonneg p f
  | succ n ih => exact add_nonneg (apply_nonneg p f) (sum_nonneg fun i _ => ih _)

theorem le_smallJet (n : ℕ) (f : A) : p f ≤ smallJet p D n f := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_add_of_nonneg_right (sum_nonneg fun _ _ => smallJet_nonneg p D n _)

theorem smallJet_le_succ (n : ℕ) (f : A) : smallJet p D n f ≤ smallJet p D (n + 1) f := by
  induction n generalizing f with
  | zero => exact le_smallJet p D 1 f
  | succ n ih => exact add_le_add le_rfl (sum_le_sum fun i _ => ih _)

theorem smallJet_mono {n k : ℕ} (h : n ≤ k) (f : A) : smallJet p D n f ≤ smallJet p D k f :=
  monotone_nat_of_le_succ (fun n => smallJet_le_succ p D n f) h

theorem smallJet_field_le (n : ℕ) (i : I) (f : A) :
    smallJet p D n (D i f) ≤ smallJet p D (n + 1) f :=
  (single_le_sum (f := fun i => smallJet p D n (D i f)) (fun _ _ => smallJet_nonneg p D n _)
    (mem_univ i)).trans (le_add_of_nonneg_left (apply_nonneg p f))

theorem smallJet_zero (n : ℕ) : smallJet p D n 0 = 0 := by
  induction n with
  | zero => exact map_zero p
  | succ n ih => simp [smallJet, ih]

theorem smallJet_add_le (n : ℕ) (f g : A) :
    smallJet p D n (f + g) ≤ smallJet p D n f + smallJet p D n g := by
  induction n generalizing f g with
  | zero => exact map_add_le_add p f g
  | succ n ih =>
    have h : ∑ i, smallJet p D n (D i (f + g)) ≤
        ∑ i, smallJet p D n (D i f) + ∑ i, smallJet p D n (D i g) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ => by
        rw [map_add]
        exact ih _ _
    calc
      _ ≤ (p f + p g) + (∑ i, smallJet p D n (D i f) + ∑ i, smallJet p D n (D i g)) :=
        add_le_add (map_add_le_add p f g) h
      _ = _ := add_add_add_comm _ _ _ _

theorem smallJet_sum_le {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → A) :
    smallJet p D n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, smallJet p D n (f i) :=
  le_sum_of_subadditive _ (smallJet_zero p D n).le (smallJet_add_le p D n) s f

theorem smallJet_smul (n : ℕ) (c : ℝ) (f : A) :
    smallJet p D n (c • f) = |c| * smallJet p D n f := by
  induction n generalizing f with
  | zero => exact map_smul_eq_mul p c f
  | succ n ih =>
    simp only [smallJet, Derivation.map_smul, ih, map_smul_eq_mul, Real.norm_eq_abs, mul_add,
      mul_sum]

variable {p D}

/-- The product count: a bound for all products of a derivative of order `i`
and a derivative of order `j`, `i + j ≤ n`, bounds the derivatives of order at most
`n` of the product. -/
theorem smallJet_mul_le (hp : ∀ a b, p (a * b) ≤ p a * p b) (n : ℕ) {a g : A} {M : ℝ}
    (h : ∀ i j, i + j ≤ n → smallJet p D i a * smallJet p D j g ≤ M) :
    smallJet p D n (a * g) ≤ (1 + 2 * Fintype.card I) ^ n * M := by
  induction n generalizing a g with
  | zero =>
    rw [pow_zero, one_mul]
    exact (hp a g).trans (h 0 0 le_rfl)
  | succ n ih =>
    have hM : 0 ≤ M := (mul_nonneg (apply_nonneg p a) (apply_nonneg p g)).trans (h 0 0 (Nat.zero_le _))
    have hB : (1 : ℝ) ≤ (1 + 2 * Fintype.card I) ^ n := one_le_pow₀ (by
      have : (0 : ℝ) ≤ Fintype.card I := Nat.cast_nonneg _
      linarith)
    have h₁ : p (a * g) ≤ (1 + 2 * Fintype.card I) ^ n * M :=
      ((hp a g).trans (h 0 0 (Nat.zero_le _))).trans (le_mul_of_one_le_left hM hB)
    have h₂ (i : I) : smallJet p D n (D i (a * g)) ≤ 2 * ((1 + 2 * Fintype.card I) ^ n * M) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g]
      refine (smallJet_add_le p D n _ _).trans ?_
      rw [two_mul]
      refine add_le_add (ih fun k l hkl => ?_) (ih fun k l hkl => ?_)
      · exact (mul_le_mul_of_nonneg_left (smallJet_field_le p D l i g)
          (smallJet_nonneg p D k a)).trans (h k (l + 1) (by omega))
      · exact (mul_le_mul_of_nonneg_right (smallJet_field_le p D k i a)
          (smallJet_nonneg p D l g)).trans (h (k + 1) l (by omega))
    calc
      _ ≤ (1 + 2 * Fintype.card I) ^ n * M +
          ∑ _i : I, 2 * ((1 + 2 * Fintype.card I) ^ n * M) :=
        add_le_add h₁ (sum_le_sum fun i _ => h₂ i)
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- A product with a function of bounded derivatives. -/
theorem smallJet_mul_le_of_bound (hp : ∀ a b, p (a * b) ≤ p a * p b) {n : ℕ} {a : A} {Λ : ℝ}
    (ha : smallJet p D n a ≤ Λ) (g : A) :
    smallJet p D n (a * g) ≤ (1 + 2 * Fintype.card I) ^ n * (Λ * smallJet p D n g) :=
  smallJet_mul_le hp n fun i j hij => mul_le_mul
    ((smallJet_mono p D (by omega : i ≤ n) a).trans ha) (smallJet_mono p D (by omega : j ≤ n) g)
    (smallJet_nonneg p D j g) ((smallJet_nonneg p D n a).trans ha)

/-- The constant of a composition with a map whose Jacobian has derivatives at most
`Λ`, for `c` fields. -/
@[expose] noncomputable def smallPullConstant (c : ℕ) (Λ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + c * ((1 + 2 * c) ^ n * (Λ * smallPullConstant c Λ n))

theorem one_le_smallPullConstant (c : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (n : ℕ) :
    1 ≤ smallPullConstant c Λ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have : 0 ≤ smallPullConstant c Λ n := zero_le_one.trans ih
    exact le_add_of_nonneg_right (by positivity)

/-- A composition `T` with a map: if the fields of `T h` are combinations of `T`
of the fields of `h` with coefficients of bounded derivatives, the derivatives
of order at most `n` of `T h` at a point are bounded by those of `h` at the
image point. -/
theorem smallJet_pull_le {q : Seminorm ℝ A} {T : A →ₗ[ℝ] A} {μ : I → I → A} {Λ : ℝ}
    (hp : ∀ a b, p (a * b) ≤ p a * p b) (hT : ∀ h, p (T h) ≤ q h)
    (hD : ∀ i h, D i (T h) = ∑ l, μ i l * T (D l h)) (hΛ : 0 ≤ Λ) (n : ℕ)
    (hμ : ∀ i l, smallJet p D n (μ i l) ≤ Λ) (h : A) :
    smallJet p D n (T h) ≤ smallPullConstant (Fintype.card I) Λ n * smallJet q D n h := by
  induction n generalizing h with
  | zero =>
    rw [smallPullConstant, one_mul]
    exact hT h
  | succ n ih =>
    set K := smallPullConstant (Fintype.card I) Λ n
    have hK : 0 ≤ K := zero_le_one.trans (one_le_smallPullConstant _ hΛ n)
    have hμ' (i l : I) : smallJet p D n (μ i l) ≤ Λ := (smallJet_le_succ p D n _).trans (hμ i l)
    have h₁ (i : I) : smallJet p D n (D i (T h)) ≤
        (1 + 2 * Fintype.card I) ^ n * (Λ * K) * ∑ l, smallJet q D n (D l h) := by
      rw [hD, mul_sum]
      refine (smallJet_sum_le p D _ n _).trans (sum_le_sum fun l _ => ?_)
      refine (smallJet_mul_le_of_bound hp (hμ' i l) _).trans ?_
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih hμ' _) hΛ) (by positivity)
    have hS : 0 ≤ ∑ l, smallJet q D n (D l h) := sum_nonneg fun l _ => smallJet_nonneg q D n _
    calc
      _ ≤ q h + ∑ _i : I, (1 + 2 * Fintype.card I) ^ n * (Λ * K) * ∑ l, smallJet q D n (D l h) :=
        add_le_add (hT h) (sum_le_sum fun i _ => h₁ i)
      _ = q h + Fintype.card I * ((1 + 2 * Fintype.card I) ^ n * (Λ * K)) *
          ∑ l, smallJet q D n (D l h) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
      _ ≤ (1 + Fintype.card I * ((1 + 2 * Fintype.card I) ^ n * (Λ * K))) *
          (q h + ∑ l, smallJet q D n (D l h)) := by
        have hq : 0 ≤ q h := apply_nonneg q h
        have hc : (0 : ℝ) ≤ Fintype.card I * ((1 + 2 * Fintype.card I) ^ n * (Λ * K)) := by
          positivity
        nlinarith only [mul_nonneg hc hq, hS]
      _ = _ := rfl

end NLW
