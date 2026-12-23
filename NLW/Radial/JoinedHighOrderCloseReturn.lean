module

public import NLW.Radial.JoinedHighOrderCloseLarge
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The cutoff return and the source of the commuted equations

Section 5.5, (5.46). Commuting the radial cutoff with the unperturbed operator returns from fewer
tangential derivatives to more at the same total order. The differentiated equation replaces the
principal radial term, and the resulting terms carry the supplied coefficient `σ`. No parameter `ε`
appears here: the asymptotic smallness `σ = o(ε)` is established for the concrete coefficients in
`NLW.Radial.JoinedHighOrderActualBounds`. Together with the commuted large perturbation this bounds
the source of the regularized equation, with the additional term `j₀ = l`, solved by the field
`F_{l,b}`.
-/

public section

open Finset

namespace NLW

namespace JoinedOuterCalculus

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]
  {d : JoinedOuterCalculus J A} {N : Seminorm ℝ A} {m : ℕ} {σ σθ β ν M₀ M ε₁ : ℝ}
  {F : A} {B : ℕ → List J → ℝ}

local notation "Low" => joinedLowSum (joinedWordSum B)

/-- The constant for one commutator term with coefficient bound `M`. -/
@[expose] noncomputable def commutatorConstant (m : ℕ) (M : ℝ) : ℝ :=
  (m + 2) * 2 ^ (m + 2) * M ^ 3

theorem commutatorConstant_nonneg (m : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    0 ≤ commutatorConstant m M := by
  have : 0 ≤ M := zero_le_one.trans hM
  unfold commutatorConstant
  positivity

/-- The bound for one commutator term at total order `n`. The energies `u`
through order `n` have the small factor `σ` and a numerical constant. The
energies `v` of lower order have a polynomial constant. -/
@[expose] noncomputable def commutatorBudget (m : ℕ) (M₀ M σ u v : ℝ) : ℝ :=
  commutatorConstant m M₀ * (σ * u) + commutatorConstant m M * v

private theorem term_le (hM : 1 ≤ M) {x y Q : ℝ} {e s : ℕ} (_hx₀ : 0 ≤ x) (hx : x ≤ m + 2)
    (he : e ≤ m + 2) (hs : s ≤ 3) (hy : 0 ≤ y) (hY : commutatorConstant m M * y ≤ Q) :
    x * 2 ^ e * M ^ s * y ≤ Q := by
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  refine le_trans ?_ hY
  unfold commutatorConstant
  gcongr
  norm_num

private theorem coeff_le {p x : A} {c X : ℝ} (hc : 0 ≤ c) (hp : ∀ v, N (p * v) ≤ c * N v) (i : ℕ)
    (hx : N (d.θ ^ i * x) ≤ X) : N (d.θ ^ i * (p * x)) ≤ c * X := by
  rw [mul_left_comm]
  exact (hp _).trans (mul_le_mul_of_nonneg_left hx hc)

private theorem sum_coeff_le (i r e : ℕ) (c : ℕ × ℕ → ℕ) (hc : ∀ z, c z ≤ 2 ^ e)
    (p x : ℕ × ℕ → A) {a X : ℝ} (ha : 0 ≤ a)
    (hp : ∀ z ∈ antidiagonal r, ∀ v, N (p z * v) ≤ a * N v)
    (hx : ∀ z ∈ antidiagonal r, N (d.θ ^ i * x z) ≤ X) :
    N (d.θ ^ i * ∑ z ∈ antidiagonal r, c z • (p z * x z)) ≤ (r + 1) * 2 ^ e * (a * X) := by
  simp only [mul_sum, mul_smul_comm]
  exact joinedSeminorm_sum_choose_le N r e c hc _ fun z hz => coeff_le ha (hp z hz) i (hx z hz)

section Terms

variable {r : ℕ} {b : List J}

private theorem Bounds.budget (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (n : ℕ) :
    0 ≤ Low n ∧ 0 ≤ σ * Low (n + 1) ∧
      commutatorConstant m M * Low n ≤ commutatorBudget m M₀ M σ (Low (n + 1)) (Low n) ∧
      commutatorConstant m M₀ * (σ * Low (n + 1)) ≤
        commutatorBudget m M₀ M σ (Low (n + 1)) (Low n) := by
  have h₁ := hB.low_nonneg n
  have h₂ := mul_nonneg h.σ_nonneg (hB.low_nonneg (n + 1))
  exact ⟨h₁, h₂,
    le_add_of_nonneg_left (mul_nonneg (commutatorConstant_nonneg m h.one_le_M₀) h₂),
    le_add_of_nonneg_right (mul_nonneg (commutatorConstant_nonneg m h.one_le_M) h₁)⟩

/-- The commutator of `∂_x^{r+1}` with the unperturbed operator. -/
private theorem Bounds.radial_commutator_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (hm : r + 1 + b.length ≤ m) :
    N (d.θ ^ (r + 1) * (d.D (r + 1) (d.L (d.W b F)) - d.L (d.D (r + 1) (d.W b F)))) ≤
      4 * commutatorBudget m M₀ M σ (Low (r + 1 + b.length + 1)) (Low (r + 1 + b.length)) := by
  obtain ⟨hl, hs, hl', hs'⟩ := h.budget hB (r + 1 + b.length)
  set Q := commutatorBudget m M₀ M σ (Low (r + 1 + b.length + 1)) (Low (r + 1 + b.length))
  have hM₀ : 0 ≤ M := zero_le_one.trans h.one_le_M
  have hr : (r : ℝ) + 1 ≤ m + 2 := by
    have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
    linarith
  have hr₀ : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have h₁ : N (d.θ ^ (r + 1) * ((r + 1) • (d.dx d.P * d.D (r + 2) (d.W b F)))) ≤ Q := by
    rw [mul_smul_comm, joinedSeminorm_nsmul]
    have h₂ := coeff_le (d := d) h.σ_nonneg h.dP (r + 1)
      (h.radial_le_low hB b (i := r + 1) (n := r + 1 + b.length + 1) (by omega) (by omega))
    have h₃ := term_le (m := m) (e := 0) (s := 0) h.one_le_M₀ hr₀ hr (by omega) (by omega) hs hs'
    calc
      _ ≤ ((r + 1 : ℕ) : ℝ) * (σ * Low (r + 1 + b.length + 1)) :=
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
      _ = ((r : ℝ) + 1) * 2 ^ 0 * M₀ ^ 0 * (σ * Low (r + 1 + b.length + 1)) := by
        push_cast
        ring
      _ ≤ _ := h₃
  have h₂ : N (d.θ ^ (r + 1) * ∑ z ∈ antidiagonal r, (r + 2).choose (z.1 + 2) •
      (d.D (z.1 + 2) d.P * d.D (z.2 + 1) (d.W b F))) ≤ Q := by
    refine (sum_coeff_le (X := Low (r + 1 + b.length)) (r + 1) r (r + 2) _
      (fun z => Nat.choose_le_two_pow _ _) _ _ hM₀
      (fun z hz => h.DP _ (by omega) (by have := mem_antidiagonal.1 hz; omega)) fun z hz => ?_).trans
      (le_trans (le_of_eq (by ring))
        (term_le (e := r + 2) (s := 1) h.one_le_M hr₀ hr (by omega) (by omega) hl hl'))
    have hz' := mem_antidiagonal.1 hz
    exact (h.θ_pow_le (by omega : z.2 ≤ r + 1) _).trans (h.radial_le_low hB b (by omega) (by omega))
  have h₃ : N (d.θ ^ (r + 1) * ((1 / 4 : ℝ) • ∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
      (d.D (z.1 + 1) d.b * d.lap (d.D z.2 (d.W b F))))) ≤ Q := by
    rw [mul_smul_comm, map_smul_eq_mul]
    have h₄ := sum_coeff_le (d := d) (N := N) (X := M₀ * (ν * Low (r + 1 + b.length + 1)))
      (r + 1) r (r + 1) (fun z => (r + 1).choose (z.1 + 1)) (fun z => Nat.choose_le_two_pow _ _)
      (fun z => d.D (z.1 + 1) d.b) (fun z => d.lap (d.D z.2 (d.W b F))) h.β_nonneg
      (fun z hz => h.Db_small _ (by omega) (by have := mem_antidiagonal.1 hz; omega)) fun z hz => by
        have hz' := mem_antidiagonal.1 hz
        exact (h.θ_pow_le (by omega : z.2 ≤ r + 1) _).trans
          (h.lap_le hB b (by omega) (by omega))
    have h₅ : β * ν * Low (r + 1 + b.length + 1) ≤ σ * Low (r + 1 + b.length + 1) :=
      mul_le_mul_of_nonneg_right h.βν (hB.low_nonneg _)
    calc
      _ ≤ 1 * N (d.θ ^ (r + 1) * ∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
          (d.D (z.1 + 1) d.b * d.lap (d.D z.2 (d.W b F)))) :=
        mul_le_mul_of_nonneg_right (by norm_num) (apply_nonneg N _)
      _ ≤ ((r : ℝ) + 1) * 2 ^ (r + 1) * (β * (M₀ * (ν * Low (r + 1 + b.length + 1)))) := by
        rw [one_mul]
        exact h₄
      _ = ((r : ℝ) + 1) * 2 ^ (r + 1) * M₀ ^ 1 * (β * ν * Low (r + 1 + b.length + 1)) := by ring
      _ ≤ _ := term_le h.one_le_M₀ hr₀ hr (by omega) (by omega)
        (mul_nonneg (mul_nonneg h.β_nonneg (zero_le_one.trans h.one_le_ν)) (hB.low_nonneg _))
        ((mul_le_mul_of_nonneg_left h₅ (commutatorConstant_nonneg m h.one_le_M₀)).trans hs')
  have h₄ : N (d.θ ^ (r + 1) * ∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
      (d.D (z.1 + 1) d.q * d.D z.2 (d.W b F))) ≤ Q := by
    refine (sum_coeff_le (X := M * Low (r + 1 + b.length)) (r + 1) r (r + 1) _
      (fun z => Nat.choose_le_two_pow _ _) _ _ hM₀
      (fun z hz => h.Dq _ (by have := mem_antidiagonal.1 hz; omega)) fun z hz => ?_).trans
      (le_trans (le_of_eq (by ring))
        (term_le (e := r + 1) (s := 2) h.one_le_M hr₀ hr (by omega) (by omega) hl hl'))
    have hz' := mem_antidiagonal.1 hz
    exact (h.θ_pow_le (by omega : z.2 ≤ r + 1) _).trans (h.value_le hB b (by omega) (by omega))
  have hsplit : ∀ t a x y z w : A, t * (a + x + y + z - w - a) =
      t * x + t * y + t * z - t * w := by
    intros
    ring
  rw [d.D_succ_L, hsplit]
  refine (map_sub_le_add N _ _).trans ((add_le_add ((map_add_le_add N _ _).trans
    (add_le_add ((map_add_le_add N _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans ?_)
  linarith

private theorem Bounds.cut_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (i : ℕ) (x : A) :
    N (d.dx d.θ * (d.θ ^ i * x)) ≤ σθ * N (d.θ ^ i * x) := h.dθ _

/-- One extra time derivative with the coefficient of the cutoff. -/
private theorem Bounds.cut_time_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (hm : r + 1 + b.length ≤ m) :
    N (d.k • (d.dx d.θ * (d.θ ^ r * d.D₀ (d.D (r + 1) (d.W b F))))) ≤
      commutatorBudget m M₀ M σ (Low (r + 1 + b.length + 1)) (Low (r + 1 + b.length)) := by
  obtain ⟨hl, hs, hl', hs'⟩ := h.budget hB (r + 1 + b.length)
  have hM₀ : 0 ≤ M₀ := zero_le_one.trans h.one_le_M₀
  have hL := hB.low_nonneg (r + 1 + b.length + 1)
  have h₁ := h.time_deriv_le hB b (i := r) (n := r + 1 + b.length + 1) (by omega) (by omega)
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  calc
    _ ≤ M₀ * (σ * (M₀ * Low (r + 1 + b.length + 1))) := by
      refine mul_le_mul h.k_le ((h.cut_le r _).trans ?_) (apply_nonneg N _) hM₀
      exact mul_le_mul h.σθ_le h₁ (apply_nonneg N _) h.σ_nonneg
    _ = 1 * 2 ^ 0 * M₀ ^ 2 * (σ * Low (r + 1 + b.length + 1)) := by ring
    _ ≤ _ := term_le h.one_le_M₀ zero_le_one (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith) (by omega) (by omega) hs hs'

/-- The first-order term with the coefficient of the cutoff. -/
private theorem Bounds.cut_first_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (hm : r + 1 + b.length ≤ m) :
    N (d.e • (d.dx d.θ * (d.θ ^ r * d.D (r + 1) (d.W b F)))) ≤
      commutatorBudget m M₀ M σ (Low (r + 1 + b.length + 1)) (Low (r + 1 + b.length)) := by
  obtain ⟨hl, hs, hl', hs'⟩ := h.budget hB (r + 1 + b.length)
  have hM₀ : 0 ≤ M := zero_le_one.trans h.one_le_M
  have h₁ := h.radial_le_low hB b (i := r) (n := r + 1 + b.length) (by omega) (by omega)
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  calc
    _ ≤ M * (1 * Low (r + 1 + b.length)) := by
      refine mul_le_mul h.e_le ((h.cut_le r _).trans ?_) (apply_nonneg N _) hM₀
      exact mul_le_mul (h.σθ_le.trans h.σ_le_one) h₁ (apply_nonneg N _) zero_le_one
    _ = 1 * 2 ^ 0 * M ^ 1 * Low (r + 1 + b.length) := by ring
    _ ≤ _ := term_le h.one_le_M zero_le_one (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith) (by omega) (by omega) hl hl'

/-- Section 5.5, (5.46): the principal radial term with the derivative of the cutoff, replaced by
means of the differentiated equation. -/
private theorem Bounds.cut_principal_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (hm : r + 1 + b.length ≤ m) {f E : A} {H R : ℝ}
    (heq : d.L F + d.T 0 F + E = f) (hf : N (d.θ ^ r * d.D r (d.W b f)) ≤ H)
    (hE : N (d.θ ^ r * d.D r (d.W b E)) ≤ R) :
    N (d.dx d.θ * (d.θ ^ r * (d.P * d.D (r + 2) (d.W b F)))) ≤ H + R +
      5 * commutatorBudget m M₀ M σ (Low (r + 1 + b.length + 1)) (Low (r + 1 + b.length)) := by
  obtain ⟨hl, hs, hl', hs'⟩ := h.budget hB (r + 1 + b.length)
  have h₂ := h.cut_time_le hB hm
  have h₃ := h.cut_first_le hB hm
  set Q := commutatorBudget m M₀ M σ (Low (r + 1 + b.length + 1)) (Low (r + 1 + b.length))
  have hM₀ : 0 ≤ M := zero_le_one.trans h.one_le_M
  have hσθ₁ : σθ ≤ 1 := h.σθ_le.trans h.σ_le_one
  have hr : (r : ℝ) + 1 ≤ m + 2 := by
    have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
    linarith
  have hr₀ : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have hone (x : A) {X : ℝ} (hx : N (d.θ ^ r * x) ≤ X) : N (d.dx d.θ * (d.θ ^ r * x)) ≤ X :=
    (h.cut_le r x).trans ((mul_le_of_le_one_left (apply_nonneg N _) hσθ₁).trans hx)
  have hL : d.dx d.θ * (d.θ ^ r * d.D r (d.L (d.W b F))) =
      d.dx d.θ * (d.θ ^ r * d.D r (d.W b f)) - d.dx d.θ * (d.θ ^ r * d.D r (d.W b E)) := by
    have h₁ : d.L F = f - d.T 0 F - E := by
      rw [← heq]
      abel
    have h₂ : d.D r (d.W b (d.T 0 F)) = d.av (d.D (r + 1) (d.W b (d.P₁ * d.av (d.dx F)))) := by
      rw [T, zero_smul, add_zero, d.dx_W, d.W_av, ← derivationPower_succ', d.D_av]
    rw [← d.W_L, h₁, map_sub, map_sub, map_sub, map_sub, h₂, mul_sub, mul_sub, mul_sub, mul_sub,
      mul_left_comm (d.dx d.θ) _ (d.av _), h.dθ_mul_large, mul_zero, sub_zero]
  have h₁ : N (d.dx d.θ * (d.θ ^ r * ∑ z ∈ antidiagonal r, (r + 1).choose (z.1 + 1) •
      (d.D (z.1 + 1) d.P * d.D (z.2 + 1) (d.W b F)))) ≤ Q := by
    refine hone _ ((sum_coeff_le (X := Low (r + 1 + b.length)) r r (r + 1) _
      (fun z => Nat.choose_le_two_pow _ _) _ _ hM₀
      (fun z hz => h.DP _ (by omega) (by have := mem_antidiagonal.1 hz; omega)) fun z hz => ?_).trans
      (le_trans (le_of_eq (by ring))
        (term_le (e := r + 1) (s := 1) h.one_le_M hr₀ hr (by omega) (by omega) hl hl')))
    have hz' := mem_antidiagonal.1 hz
    exact (h.θ_pow_le (by omega : z.2 ≤ r) _).trans (h.radial_le_low hB b (by omega) (by omega))
  have h₄ : N ((1 / 4 : ℝ) • (d.dx d.θ * (d.θ ^ r * ∑ z ∈ antidiagonal r, r.choose z.1 •
      (d.D z.1 d.b * d.lap (d.D z.2 (d.W b F)))))) ≤ Q := by
    rw [map_smul_eq_mul]
    have h₅ := sum_coeff_le (d := d) (N := N) (X := M₀ * (ν * Low (r + 1 + b.length + 1)))
      r r r (fun z => r.choose z.1) (fun z => Nat.choose_le_two_pow _ _)
      (fun z => d.D z.1 d.b) (fun z => d.lap (d.D z.2 (d.W b F)))
      (zero_le_one.trans h.one_le_M₀)
      (fun z hz => h.Db _ (by have := mem_antidiagonal.1 hz; omega)) fun z hz => by
        have hz' := mem_antidiagonal.1 hz
        exact (h.θ_pow_le (by omega : z.2 ≤ r) _).trans (h.lap_le hB b (by omega) (by omega))
    have h₆ : σθ * ν * Low (r + 1 + b.length + 1) ≤ σ * Low (r + 1 + b.length + 1) :=
      mul_le_mul_of_nonneg_right h.σθν (hB.low_nonneg _)
    calc
      _ ≤ 1 * (σθ * (((r : ℝ) + 1) * 2 ^ r * (M₀ * (M₀ * (ν * Low (r + 1 + b.length + 1)))))) :=
        mul_le_mul (by norm_num) ((h.cut_le r _).trans
          (mul_le_mul_of_nonneg_left h₅ h.σθ_nonneg)) (apply_nonneg N _) zero_le_one
      _ = ((r : ℝ) + 1) * 2 ^ r * M₀ ^ 2 * (σθ * ν * Low (r + 1 + b.length + 1)) := by ring
      _ ≤ _ := term_le h.one_le_M₀ hr₀ hr (by omega) (by omega)
        (mul_nonneg (mul_nonneg h.σθ_nonneg (zero_le_one.trans h.one_le_ν)) (hB.low_nonneg _))
        ((mul_le_mul_of_nonneg_left h₆ (commutatorConstant_nonneg m h.one_le_M₀)).trans hs')
  have h₅ : N (d.dx d.θ * (d.θ ^ r * ∑ z ∈ antidiagonal r, r.choose z.1 •
      (d.D z.1 d.q * d.D z.2 (d.W b F)))) ≤ Q := by
    refine hone _ ((sum_coeff_le (X := M * Low (r + 1 + b.length)) r r r _
      (fun z => Nat.choose_le_two_pow _ _) _ _ hM₀
      (fun z hz => h.Dq _ (by have := mem_antidiagonal.1 hz; omega)) fun z hz => ?_).trans
      (le_trans (le_of_eq (by ring))
        (term_le (e := r) (s := 2) h.one_le_M hr₀ hr (by omega) (by omega) hl hl')))
    have hz' := mem_antidiagonal.1 hz
    exact (h.θ_pow_le (by omega : z.2 ≤ r) _).trans (h.value_le hB b (by omega) (by omega))
  have h₆ := hone _ hf
  have h₇ := hone _ hE
  rw [d.P_mul_D]
  simp only [mul_add, mul_sub, mul_smul_comm, hL]
  simp only [← mul_smul_comm] at h₁ h₂ h₃ h₄ h₅ ⊢
  refine (map_add_le_add N _ _).trans ?_
  refine (add_le_add ((map_sub_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans
    (add_le_add ((map_sub_le_add N _ _).trans (add_le_add ((map_sub_le_add N _ _).trans
      (add_le_add ((map_sub_le_add N _ _).trans (add_le_add h₆ h₇)) h₁)) h₂)) h₃)) h₄)) h₅).trans ?_
  linarith

/-- The second derivative of a power of the cutoff. The square of the first
derivative is bounded by one factor of the cutoff. -/
private theorem Bounds.ddθ_pow_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (r : ℕ) (Z : A) :
    N (d.dx (d.dx (d.θ ^ (r + 1))) * Z) ≤ (r + 1) * ((r + 1) * M * N (d.θ ^ r * Z)) := by
  have hZ := apply_nonneg N (d.θ ^ r * Z)
  have h₁ : N (d.dx (d.dx d.θ) * (d.θ ^ r * Z)) ≤ M * N (d.θ ^ r * Z) := h.ddθ _
  have h₂ : N (d.dx (d.θ ^ r) * d.dx d.θ * Z) ≤ r * (M * N (d.θ ^ r * Z)) := by
    cases r with
    | zero => simp
    | succ s =>
      rw [d.dx_θ_pow, smul_mul_assoc, smul_mul_assoc, joinedSeminorm_nsmul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have h₃ := h.dθ_sq (d.θ ^ s * Z)
      rw [← mul_assoc d.θ, ← pow_succ'] at h₃
      rw [show d.θ ^ s * d.dx d.θ * d.dx d.θ * Z = d.dx d.θ ^ 2 * (d.θ ^ s * Z) by ring]
      exact h₃
  have h₃ : d.dx (d.dx (d.θ ^ (r + 1))) * Z = (r + 1 : ℕ) •
      (d.dx (d.dx d.θ) * (d.θ ^ r * Z) + d.dx (d.θ ^ r) * d.dx d.θ * Z) := by
    rw [d.dx_θ_pow, map_nsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_mul_assoc]
    congr 1
    ring
  rw [h₃, joinedSeminorm_nsmul]
  push_cast
  refine mul_le_mul_of_nonneg_left ((map_add_le_add N _ _).trans ?_) (by positivity)
  linarith

/-- Section 5.5, (5.46): the commutator of the unperturbed operator with `θ^{r+1} ∂_x^{r+1} Y^b`. -/
theorem Bounds.unperturbed_commutator_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (hm : r + 1 + b.length ≤ m) {f E : A} {H R : ℝ}
    (heq : d.L F + d.T 0 F + E = f) (hf : N (d.θ ^ r * d.D r (d.W b f)) ≤ H)
    (hE : N (d.θ ^ r * d.D r (d.W b E)) ≤ R) :
    N (d.θ ^ (r + 1) * d.D (r + 1) (d.W b (d.L F)) - d.L (d.field F (r + 1) b)) ≤
      (m + 2) * (2 * (H + R) + 18 *
        commutatorBudget m M₀ M σ (Low (r + 1 + b.length + 1)) (Low (r + 1 + b.length))) := by
  obtain ⟨hl, hs, hl', hs'⟩ := h.budget hB (r + 1 + b.length)
  have hp := h.cut_principal_le hB hm heq hf hE
  have ht := h.cut_time_le hB hm
  have he := h.cut_first_le hB hm
  have h₆ := h.radial_commutator_le hB hm
  set Q := commutatorBudget m M₀ M σ (Low (r + 1 + b.length + 1)) (Low (r + 1 + b.length))
  have hM₀ : 0 ≤ M := zero_le_one.trans h.one_le_M
  have hQ₀ : 0 ≤ Q := (mul_nonneg (commutatorConstant_nonneg m h.one_le_M) hl).trans hl'
  have hHR : 0 ≤ H + R := add_nonneg ((apply_nonneg N _).trans hf) ((apply_nonneg N _).trans hE)
  have hr : (r : ℝ) + 1 ≤ m + 2 := by
    have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
    linarith
  have hr₀ : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
  have hm₁ : (1 : ℝ) ≤ m + 2 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  set Z := d.D (r + 1) (d.W b F)
  have hZle : N (d.θ ^ r * Z) ≤ Low (r + 1 + b.length) :=
    h.radial_le_low hB b (by omega) (by omega)
  have hcut (x : A) : d.dx (d.θ ^ (r + 1)) * x =
      (r + 1 : ℕ) • (d.dx d.θ * (d.θ ^ r * x)) := by
    rw [d.dx_θ_pow, smul_mul_assoc]
    congr 1
    ring
  have hmul (x : A) {X : ℝ} (hx : N x ≤ X) : N ((r + 1 : ℕ) • x) ≤ (m + 2) * X := by
    rw [joinedSeminorm_nsmul]
    push_cast
    exact mul_le_mul hr hx (apply_nonneg N _) (by linarith)
  have h₁ : N (2 * (d.dx (d.θ ^ (r + 1)) * (d.P * d.dx Z))) ≤
      2 * ((m + 2) * (H + R + 5 * Q)) := by
    rw [hcut, two_mul, two_mul]
    have h₂ := hmul _ hp
    exact (map_add_le_add N _ _).trans (add_le_add h₂ h₂)
  have h₂ : N (d.k • (d.dx (d.θ ^ (r + 1)) * d.D₀ Z)) ≤ (m + 2) * Q := by
    rw [hcut, smul_comm]
    exact hmul _ ht
  have h₃ : N (d.P * (d.dx (d.dx (d.θ ^ (r + 1))) * Z)) ≤ (m + 2) * Q := by
    calc
      _ ≤ M * ((r + 1) * ((r + 1) * M * Low (r + 1 + b.length))) :=
        (h.P_le _).trans (mul_le_mul_of_nonneg_left ((h.ddθ_pow_le r Z).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZle (by positivity)) hr₀)) hM₀)
      _ = (r + 1) * (((r : ℝ) + 1) * 2 ^ 0 * M ^ 2 * Low (r + 1 + b.length)) := by ring
      _ ≤ _ := mul_le_mul hr (term_le h.one_le_M hr₀ hr (by omega) (by omega) hl hl')
        (by positivity) (by linarith)
  have h₄ : N (d.dx d.P * (d.dx (d.θ ^ (r + 1)) * Z)) ≤ (m + 2) * Q := by
    have h₅ : N (d.dx (d.θ ^ (r + 1)) * Z) ≤ (m + 2) * Low (r + 1 + b.length) := by
      rw [hcut]
      exact hmul _ ((h.cut_le r Z).trans ((mul_le_of_le_one_left (apply_nonneg N _)
        (h.σθ_le.trans h.σ_le_one)).trans hZle))
    have h₆ := term_le (m := m) (e := 0) (s := 0) h.one_le_M zero_le_one hm₁ (by omega) (by omega)
      hl hl'
    calc
      _ ≤ 1 * ((m + 2) * Low (r + 1 + b.length)) :=
        (h.dP _).trans (mul_le_mul h.σ_le_one h₅ (apply_nonneg N _) zero_le_one)
      _ = (m + 2) * (1 * 2 ^ 0 * M ^ 0 * Low (r + 1 + b.length)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₆ (by linarith)
  have h₅ : N (d.e • (d.dx (d.θ ^ (r + 1)) * Z)) ≤ (m + 2) * Q := by
    rw [hcut, smul_comm]
    exact hmul _ he
  have h₇ : d.θ ^ (r + 1) * d.D (r + 1) (d.W b (d.L F)) - d.L (d.field F (r + 1) b) =
      d.θ ^ (r + 1) * (d.D (r + 1) (d.L (d.W b F)) - d.L Z) -
        (2 * (d.dx (d.θ ^ (r + 1)) * (d.P * d.dx Z)) + d.k • (d.dx (d.θ ^ (r + 1)) * d.D₀ Z) +
          d.P * (d.dx (d.dx (d.θ ^ (r + 1))) * Z) + d.dx d.P * (d.dx (d.θ ^ (r + 1)) * Z) -
          d.e • (d.dx (d.θ ^ (r + 1)) * Z)) := by
    have h₈ := d.mul_L (d.Y_pow d.Y_θ (r + 1)) Z
    rw [mul_sub, h₈, d.W_L, field]
    abel
  have h₈ : 4 * Q ≤ (m + 2) * (4 * Q) := le_mul_of_one_le_left (by linarith) hm₁
  rw [h₇]
  refine (map_sub_le_add N _ _).trans ((add_le_add h₆ ((map_sub_le_add N _ _).trans
    (add_le_add ((map_add_le_add N _ _).trans (add_le_add ((map_add_le_add N _ _).trans
      (add_le_add ((map_add_le_add N _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅))).trans ?_)
  linarith

end Terms

/-- Section 5.5: the source of the regularized equation with the additional term `j₀ = l` solved by
`F_{l,b}`. Here `E` is the regularized small perturbation applied to `F`, `E'` is the same operator
applied to the commuted field, and `f` is the source. The estimate contains the coupling to one more
radial and one fewer tangential derivative with the factor `ε₁`, the fields of the same total order
with the small factor `σ` and a numerical constant, and lower orders with a polynomial constant. -/
theorem Bounds.commuted_source_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (l : ℕ) (b : List J) (hm : l + b.length ≤ m)
    {f E E' : A} {H R : ℝ} (heq : d.L F + d.T 0 F + E = f)
    (hf : ∀ i, i + b.length ≤ m → N (d.θ ^ i * d.D i (d.W b f)) ≤ H)
    (hE : ∀ i, i + 1 + b.length ≤ m → N (d.θ ^ i * d.D i (d.W b E)) ≤ R)
    (hE' : N (d.θ ^ l * d.D l (d.W b E) - E') ≤ R) :
    N (d.L (d.field F l b) + d.T l (d.field F l b) + E') ≤
      (m + 2) * (3 * (H + R) + 18 *
        commutatorBudget m M₀ M σ (Low (l + b.length + 1)) (Low (l + b.length))) +
      (m + 2) * 2 ^ (m + 3) *
        (ε₁ * (joinedShiftTerm (joinedWordSum B) l b.length + Low (l + b.length))) := by
  obtain ⟨hl, hs, hl', hs'⟩ := h.budget hB (l + b.length)
  have hQ₀ : 0 ≤ commutatorBudget m M₀ M σ (Low (l + b.length + 1)) (Low (l + b.length)) :=
    (mul_nonneg (commutatorConstant_nonneg m h.one_le_M) hl).trans hl'
  have hH₀ : 0 ≤ H := (apply_nonneg N _).trans (hf l hm)
  have hR₀ : 0 ≤ R := (apply_nonneg N _).trans hE'
  have hm₁ : (1 : ℝ) ≤ m + 2 := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h₁ : N (d.θ ^ l * d.D l (d.W b (d.L F)) - d.L (d.field F l b)) ≤
      (m + 2) * (2 * (H + R) + 18 *
        commutatorBudget m M₀ M σ (Low (l + b.length + 1)) (Low (l + b.length))) := by
    cases l with
    | zero =>
      rw [field, pow_zero, one_mul, one_mul, derivationPower_zero, derivationPower_zero, d.W_L,
        sub_self, map_zero]
      positivity
    | succ r => exact h.unperturbed_commutator_le hB hm heq (hf r (by omega)) (hE r hm)
  have h₂ := h.large_commutator_le hB l b hm
  have h₃ : d.L (d.field F l b) + d.T l (d.field F l b) + E' =
      d.θ ^ l * d.D l (d.W b f) - (d.θ ^ l * d.D l (d.W b (d.L F)) - d.L (d.field F l b)) -
        (d.θ ^ l * d.D l (d.W b (d.T 0 F)) - d.T l (d.field F l b)) -
        (d.θ ^ l * d.D l (d.W b E) - E') := by
    rw [← heq]
    simp only [map_add, mul_add]
    abel
  have h₄ : H + R ≤ (m + 2) * (H + R) := le_mul_of_one_le_left (by linarith) hm₁
  rw [h₃]
  refine (map_sub_le_add N _ _).trans ((add_le_add ((map_sub_le_add N _ _).trans (add_le_add
    ((map_sub_le_add N _ _).trans (add_le_add (hf l hm) h₁)) h₂)) hE').trans ?_)
  linarith

end JoinedOuterCalculus

end NLW
