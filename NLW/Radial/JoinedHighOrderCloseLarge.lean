module

public import NLW.Radial.JoinedHighOrderCloseBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The commuted large perturbation

Section 5.5, the waves in step 3 of the proof of Proposition 5.8. Apply `θ^l ∂_x^l Y^b` to `∂_x Π_τ
P₁ Π_τ ∂_x F`. The terms in which no derivative, or exactly one radial derivative in addition to the
exterior one, falls on `P₁` form the regularized perturbation of (5.37) and (5.39) with `j₀ = l`
applied to `F_{l,b}`. If one tangential derivative falls on `P₁`, one obtains the field with one
more radial and one fewer tangential derivative, with coefficient `O(ε)`. All other terms have lower
total order.
-/

public section

open Finset

namespace NLW

namespace JoinedOuterCalculus

variable {J A : Type*} [Fintype J] [CommRing A] [Algebra ℝ A]

/-- The functions with a derivative of `P₁` as a factor. -/
private def largeSpan (d : JoinedOuterCalculus J A) : Submodule ℝ A :=
  Submodule.span ℝ {x | ∃ (a : List J) (i : ℕ) (v : A), x = d.D i (d.W a d.P₁) * v}

private theorem mem_largeSpan (d : JoinedOuterCalculus J A) (a : List J) (i : ℕ) (v : A) :
    d.D i (d.W a d.P₁) * v ∈ d.largeSpan :=
  Submodule.subset_span ⟨a, i, v, rfl⟩

private theorem dx_mem_largeSpan (d : JoinedOuterCalculus J A) {x : A} (hx : x ∈ d.largeSpan) :
    d.dx x ∈ d.largeSpan := by
  have h : d.largeSpan ≤ d.largeSpan.comap d.dx.toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, i, v, rfl⟩
    change d.dx (d.D i (d.W a d.P₁) * v) ∈ d.largeSpan
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v, ← derivationPower_succ]
    exact add_mem (d.mem_largeSpan a i _) (d.mem_largeSpan a (i + 1) v)
  exact h hx

private theorem Y_mem_largeSpan (d : JoinedOuterCalculus J A) (j : J) {x : A}
    (hx : x ∈ d.largeSpan) : d.Y j x ∈ d.largeSpan := by
  have h : d.largeSpan ≤ d.largeSpan.comap (d.Y j).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, i, v, rfl⟩
    change d.Y j (d.D i (d.W a d.P₁) * v) ∈ d.largeSpan
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm v, ← d.D_Y, ← derivationWord_cons]
    exact add_mem (d.mem_largeSpan a i _) (d.mem_largeSpan (j :: a) i v)
  exact h hx

private theorem D_W_mem_largeSpan (d : JoinedOuterCalculus J A) (l : ℕ) (b : List J) (v : A) :
    d.D l (d.W b (d.P₁ * v)) ∈ d.largeSpan := by
  have h₁ : d.W b (d.P₁ * v) ∈ d.largeSpan := by
    induction b with
    | nil => exact d.mem_largeSpan [] 0 v
    | cons j b ih => exact d.Y_mem_largeSpan j ih
  induction l with
  | zero => exact h₁
  | succ l ih => exact d.dx_mem_largeSpan ih

variable {d : JoinedOuterCalculus J A} {N : Seminorm ℝ A} {m : ℕ} {σ σθ β ν M₀ M ε₁ : ℝ}
  {F : A} {B : ℕ → List J → ℝ}

local notation "Low" => joinedLowSum (joinedWordSum B)

private theorem Bounds.θ_mul_av (h : d.Bounds N m σ σθ β ν M₀ M ε₁) {x : A}
    (hx : x ∈ d.largeSpan) : d.θ * d.av x = d.av x := by
  have h₁ : d.largeSpan ≤ LinearMap.ker (LinearMap.mulLeft ℝ d.θ ∘ₗ d.av - d.av) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, i, v, rfl⟩
    exact sub_eq_zero.2 (h.av_θ a i v)
  exact sub_eq_zero.1 (h₁ hx)

/-- Section 5.5: `θ = 1` near the averaged large perturbation, so the cutoff does not change it. -/
theorem Bounds.θ_pow_mul_large (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (n l : ℕ) (b : List J) (v : A) :
    d.θ ^ n * d.av (d.D l (d.W b (d.P₁ * v))) = d.av (d.D l (d.W b (d.P₁ * v))) := by
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [pow_succ, mul_assoc, h.θ_mul_av (d.D_W_mem_largeSpan l b v), ih]

/-- Section 5.5, after (5.46): the large perturbation is absent on the support of the derivative of
the cutoff. -/
theorem Bounds.dθ_mul_large (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (l : ℕ) (b : List J) (v : A) :
    d.dx d.θ * d.av (d.D l (d.W b (d.P₁ * v))) = 0 := by
  have hx := d.D_W_mem_largeSpan l b v
  have h₁ := congrArg d.dx (h.θ_mul_av hx)
  have h₂ := h.θ_mul_av (d.dx_mem_largeSpan hx)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, d.dx_av, h₂] at h₁
  rw [mul_comm]
  exact add_eq_left.1 h₁

private theorem Bounds.av_θ_pow (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (a : List J) (i l : ℕ) (v : A) :
    d.av (d.D i (d.W a d.P₁) * d.av (d.θ ^ l * v)) =
      d.av (d.D i (d.W a d.P₁) * d.av v) := by
  induction l with
  | zero => rw [pow_zero, one_mul]
  | succ l ih => rw [pow_succ', mul_assoc, h.large_θ, ih]

private theorem Bounds.av_dx_field (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (a : List J) (i l : ℕ)
    (b : List J) :
    d.av (d.D i (d.W a d.P₁) * d.av (d.dx (d.field F l b))) =
      d.av (d.D i (d.W a d.P₁) * d.av (d.D (l + 1) (d.W b F))) := by
  cases l with
  | zero => rw [field, pow_zero, one_mul, derivationPower_zero, derivationPower_one]
  | succ l =>
    rw [dx_field_succ, ← mul_smul_comm, map_add, mul_add, map_add, h.av_θ_pow, h.large_dθ,
      add_zero]

/-- The regularized large perturbation applied to the commuted field. -/
private theorem Bounds.T_field (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (l : ℕ) (b : List J) :
    d.T l (d.field F l b) = d.av (d.P₁ * d.av (d.D (l + 2) (d.W b F))) +
      (l + 1) • d.av (d.dx d.P₁ * d.av (d.D (l + 1) (d.W b F))) := by
  have h₀ := h.av_dx_field (F := F) [] 0 l b
  have h₁ := h.av_dx_field (F := F) [] 1 l b
  rw [derivationWord_nil, derivationPower_zero] at h₀
  rw [derivationWord_nil, derivationPower_one] at h₁
  rw [T, h₀, h₁, d.dx_av, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, d.dx_av,
    ← derivationPower_succ, mul_comm (d.av _) (d.dx d.P₁), succ_nsmul']
  abel

private theorem D_W_flux (l : ℕ) (c : List J) :
    d.D l (d.W c (d.av (d.dx F))) = d.av (d.D (l + 1) (d.W c F)) := by
  rw [d.W_av, d.D_av, d.dx_W, derivationPower_succ']

/-- The remainder with at least two radial derivatives on `P₁`. -/
private noncomputable def largeRadialRest (d : JoinedOuterCalculus J A) (F : A) (b : List J) :
    ℕ → A
  | 0 => 0
  | r + 1 => ∑ z ∈ antidiagonal r, (r + 2).choose (z.1 + 2) •
      d.av (d.D (z.1 + 2) d.P₁ * d.av (d.D (z.2 + 1) (d.W b F)))

/-- The remainder with a tangential derivative on `P₁`. -/
private noncomputable def largeWordRest (d : JoinedOuterCalculus J A) (F : A) (l : ℕ)
    (y : List J × List J) : A :=
  ∑ z ∈ antidiagonal (l + 1), (l + 1).choose z.1 •
    d.av (d.D z.1 (d.W y.1 d.P₁) * d.av (d.D (z.2 + 1) (d.W y.2 F)))

private theorem Bounds.commuted_large (h : d.Bounds N m σ σθ β ν M₀ M ε₁) (l : ℕ) (b : List J) :
    d.D l (d.W b (d.T 0 F)) = d.T l (d.field F l b) + d.largeRadialRest F b l +
      ((derivationSplits b).map (d.largeWordRest F l)).sum := by
  have h₁ : d.D l (d.W b (d.T 0 F)) =
      d.av (d.D (l + 1) (d.W b (d.P₁ * d.av (d.dx F)))) := by
    rw [T, zero_smul, add_zero, d.dx_W, d.W_av, ← derivationPower_succ', d.D_av]
  have h₂ : d.av (d.D (l + 1) (d.P₁ * d.W b (d.av (d.dx F)))) =
      d.T l (d.field F l b) + d.largeRadialRest F b l := by
    rw [h.T_field]
    cases l with
    | zero =>
      simp only [largeRadialRest, add_zero, zero_add, one_smul, Derivation.leibniz, smul_eq_mul, map_add, d.dx_av, d.W_av, d.dx_W, derivationPower_succ,
        derivationPower_zero]
      rw [mul_comm (d.av _) (d.dx d.P₁)]
    | succ r =>
      rw [show r + 1 + 1 = r + 2 by rfl, derivationPower_mul_succ_succ]
      simp only [D_W_flux, map_add, map_nsmul, map_sum, largeRadialRest]
  have h₃ (y : List J × List J) : d.av (d.D (l + 1) (d.W y.1 d.P₁ *
      d.W y.2 (d.av (d.dx F)))) = d.largeWordRest F l y := by
    simp only [largeWordRest, derivationPower_mul, map_sum, map_nsmul, D_W_flux]
  rw [h₁, derivationWord_mul, map_add, map_add, h₂]
  congr 1
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun y _ => h₃ y)

private theorem joinedSeminorm_list_sum_le (N : Seminorm ℝ A) {ι : Type*} (l : List ι) (f : ι → A)
    {X : ℝ} (h : ∀ i ∈ l, N (f i) ≤ X) : N (l.map f).sum ≤ l.length * X := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact (map_add_le_add N _ _).trans (by
      have h₁ := h i List.mem_cons_self
      have h₂ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
      linarith)

private theorem Bounds.largeRadialRest_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (l : ℕ) (b : List J) (hm : l + b.length ≤ m) :
    N (d.largeRadialRest F b l) ≤ (m + 2) * 2 ^ (m + 2) * (ε₁ * Low (l + b.length)) := by
  have hL := mul_nonneg h.ε₁_nonneg (hB.low_nonneg (l + b.length))
  cases l with
  | zero =>
    rw [largeRadialRest, map_zero]
    positivity
  | succ r =>
    rw [largeRadialRest]
    refine (joinedSeminorm_sum_choose_le N r (r + 2) _ (fun z => Nat.choose_le_two_pow _ _) _
      (X := ε₁ * Low (r + 1 + b.length)) fun z hz => ?_).trans ?_
    · have hz' := mem_antidiagonal.1 hz
      have h₁ := h.large [] (z.1 + 2) (by simp only [List.length_nil]; omega)
        (d.D (z.2 + 1) (d.W b F)) z.2
      exact h₁.trans (mul_le_mul_of_nonneg_left
        (h.radial_le_low hB b (by omega) (by omega)) h.ε₁_nonneg)
    · refine mul_le_mul_of_nonneg_right ?_ hL
      have h₁ : (r : ℝ) + 1 ≤ m + 2 := by
        have : (r : ℝ) ≤ m := by exact_mod_cast (by omega : r ≤ m)
        linarith
      gcongr
      · norm_num
      · omega

private theorem Bounds.largeWordRest_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (l : ℕ) (b : List J) (hm : l + b.length ≤ m)
    {y : List J × List J} (hy : y ∈ derivationSplits b) :
    N (d.largeWordRest F l y) ≤ (l + 2) * 2 ^ (l + 1) *
      (ε₁ * (joinedShiftTerm (joinedWordSum B) l b.length + Low (l + b.length))) := by
  obtain ⟨hy₁, hy₂⟩ := length_of_mem_derivationSplits hy
  have hshift : 0 ≤ joinedShiftTerm (joinedWordSum B) l b.length := by
    cases b with
    | nil => exact le_rfl
    | cons j b => exact hB.sum_nonneg _ _
  rw [largeWordRest]
  refine (joinedSeminorm_sum_choose_le N (l + 1) (l + 1) _ (fun z => Nat.choose_le_two_pow _ _) _
    (X := ε₁ * (joinedShiftTerm (joinedWordSum B) l b.length + Low (l + b.length)))
    fun z hz => ?_).trans (le_of_eq ?_)
  · have hz' := mem_antidiagonal.1 hz
    refine (h.large y.1 z.1 (by omega) (d.D (z.2 + 1) (d.W y.2 F)) z.2).trans
      (mul_le_mul_of_nonneg_left ?_ h.ε₁_nonneg)
    by_cases hc : z.1 + y.1.length = 1
    · have hz₂ : z.2 = l + 1 := by omega
      have hb : b.length = y.2.length + 1 := by omega
      have h₁ := h.radial_le hB y.2 (i := l + 1) (by omega)
      have h₂ := le_joinedWordSum hB.nonneg (l + 1) y.2
      rw [hz₂, hb]
      rw [show l + 1 + y.2.length = l + (y.2.length + 1) by omega] at h₁
      change _ ≤ joinedWordSum B (l + 1) y.2.length + _
      linarith
    · have h₁ := h.radial_le_low hB y.2 (i := z.2) (n := l + b.length) (by omega) (by omega)
      linarith
  · push_cast
    ring

/-- Section 5.5: the commuted large perturbation. The term with `j₀ = l` in (5.39) absorbs the
contribution of one radial derivative on `P₁`. The remainder at the same total order is the field
with one more radial and one fewer tangential derivative, with the factor `ε₁`. -/
theorem Bounds.large_commutator_le (h : d.Bounds N m σ σθ β ν M₀ M ε₁)
    (hB : d.EnergyBounds N F B ν M) (l : ℕ) (b : List J) (hm : l + b.length ≤ m) :
    N (d.θ ^ l * d.D l (d.W b (d.T 0 F)) - d.T l (d.field F l b)) ≤
      (m + 2) * 2 ^ (m + 3) *
        (ε₁ * (joinedShiftTerm (joinedWordSum B) l b.length + Low (l + b.length))) := by
  set X := ε₁ * (joinedShiftTerm (joinedWordSum B) l b.length + Low (l + b.length)) with hX
  have hshift : 0 ≤ joinedShiftTerm (joinedWordSum B) l b.length := by
    cases b with
    | nil => exact le_rfl
    | cons j b => exact hB.sum_nonneg _ _
  have hlow := hB.low_nonneg (l + b.length)
  have hX₀ : 0 ≤ X := mul_nonneg h.ε₁_nonneg (add_nonneg hshift hlow)
  have h₀ : d.θ ^ l * d.D l (d.W b (d.T 0 F)) = d.D l (d.W b (d.T 0 F)) := by
    rw [T, zero_smul, add_zero, d.dx_W, d.W_av, ← derivationPower_succ', d.D_av]
    exact h.θ_pow_mul_large l (l + 1) b _
  rw [h₀, h.commuted_large, add_assoc, add_sub_cancel_left]
  have h₁ : N (d.largeRadialRest F b l) ≤ (m + 2) * 2 ^ (m + 2) * X :=
    (h.largeRadialRest_le hB l b hm).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hshift) h.ε₁_nonneg) (by positivity))
  have h₂ : N ((derivationSplits b).map (d.largeWordRest F l)).sum ≤
      (m + 2) * 2 ^ (m + 2) * X := by
    refine (joinedSeminorm_list_sum_le N _ _
      (fun y hy => h.largeWordRest_le hB l b hm hy)).trans ?_
    have h₃ : ((derivationSplits b).length : ℝ) ≤ 2 ^ b.length := by
      exact_mod_cast length_derivationSplits_le b
    have h₄ : (l : ℝ) + 2 ≤ m + 2 := by
      have : (l : ℝ) ≤ m := by exact_mod_cast (by omega : l ≤ m)
      linarith
    calc
      _ ≤ 2 ^ b.length * ((m + 2) * 2 ^ (l + 1) * X) := by gcongr
      _ = (m + 2) * 2 ^ (l + b.length + 1) * X := by ring
      _ ≤ _ := by
        gcongr
        · norm_num
        · omega
  calc
    _ ≤ _ := map_add_le_add N _ _
    _ ≤ (m + 2) * 2 ^ (m + 2) * X + (m + 2) * 2 ^ (m + 2) * X := add_le_add h₁ h₂
    _ = _ := by ring

end JoinedOuterCalculus

end NLW
