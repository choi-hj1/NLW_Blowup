module

public import NLW.Radial.DirectionalLinearNorm
public import NLW.Radial.DirectionalLinearWidthNorm

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Operators of finite order between averages

Section 5.6. The perturbation in the regularized operator has the form `Π V Π`, where `Π` is an
average and `V` is an operator of second order in the given fields with smooth coefficients. At
fixed parameters the orders of such operators are recorded in `L²` seminorms with compact support.
From the bounds of the averages of a given width it is deduced that `Π V Π` is bounded with all
derivatives by the function itself, and that `Π V Π - V` is of the size of the width with a loss of
three derivatives.
-/

public section

open Finset MeasureTheory
open scoped ContDiff

namespace NLW

section Order

variable {A I : Type*} [CommRing A] [Algebra ℝ A] [Fintype I]

/-- Every element of the algebra acts as a bounded multiplication operator in the seminorm. -/
@[expose] def LineMultiplier (p : Seminorm ℝ A) : Prop :=
  ∀ a : A, ∃ M : ℝ, 0 ≤ M ∧ ∀ u, p (a * u) ≤ M * p u

/-- The operator `V` is of order at most `d` in the fields `D`: for every `k` the derivatives of order at
most `k` of `V u` are bounded by those of order at most `k + d` of `u`. -/
@[expose] def LineOrder (p : Seminorm ℝ A) (D : I → Derivation ℝ A A) (d : ℕ) (V : A →ₗ[ℝ] A) : Prop :=
  ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, smallJet p D k (V u) ≤ C * smallJet p D (k + d) u

variable {p : Seminorm ℝ A} {D : I → Derivation ℝ A A} {d d' : ℕ} {V V' : A →ₗ[ℝ] A}

/-- Leibniz' rule: a multiplication operator is of order zero. -/
theorem LineMultiplier.order (hp : LineMultiplier p) (a : A) : LineOrder p D 0 (LinearMap.mulLeft ℝ a) := by
  intro k
  induction k generalizing a with
  | zero => exact hp a
  | succ k ih =>
    obtain ⟨M, hM, h⟩ := hp a
    choose C₁ hC₁ h₁ using fun i => ih (D i a)
    obtain ⟨C₂, hC₂, h₂⟩ := ih a
    refine ⟨M + ∑ i, (C₂ + C₁ i), add_nonneg hM (sum_nonneg fun i _ => add_nonneg hC₂ (hC₁ i)),
      fun u => ?_⟩
    rw [add_mul, sum_mul]
    refine add_le_add ((h u).trans (mul_le_mul_of_nonneg_left (le_smallJet p D (k + 1) u) hM))
      (sum_le_sum fun i _ => ?_)
    have he : D i (LinearMap.mulLeft ℝ a u) =
        LinearMap.mulLeft ℝ a (D i u) + LinearMap.mulLeft ℝ (D i a) u := by
      change D i (a * u) = a * D i u + D i a * u
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm u]
    rw [he, add_mul]
    refine (smallJet_add_le _ _ _ _ _).trans (add_le_add ?_ ?_)
    · exact (h₂ (D i u)).trans (mul_le_mul_of_nonneg_left (smallJet_field_le p D k i u) hC₂)
    · exact (h₁ i u).trans (mul_le_mul_of_nonneg_left (smallJet_le_succ p D k u) (hC₁ i))

theorem lineOrder_field (i : I) : LineOrder p D 1 (D i).toLinearMap := fun k =>
  ⟨1, zero_le_one, fun u => (smallJet_field_le p D k i u).trans_eq (one_mul _).symm⟩

theorem LineOrder.mono (h : LineOrder p D d V) (hd : d ≤ d') : LineOrder p D d' V := fun k => by
  obtain ⟨C, hC, h⟩ := h k
  exact ⟨C, hC, fun u => (h u).trans (mul_le_mul_of_nonneg_left (smallJet_mono p D (by omega) u) hC)⟩

theorem LineOrder.comp (h : LineOrder p D d V) (h' : LineOrder p D d' V') :
    LineOrder p D (d + d') (V ∘ₗ V') := fun k => by
  obtain ⟨C, hC, h⟩ := h k
  obtain ⟨C', hC', h'⟩ := h' (k + d)
  refine ⟨C * C', mul_nonneg hC hC', fun u => ?_⟩
  rw [mul_assoc, ← add_assoc]
  exact (h (V' u)).trans (mul_le_mul_of_nonneg_left (h' u) hC)

theorem LineOrder.add (h : LineOrder p D d V) (h' : LineOrder p D d V') :
    LineOrder p D d (V + V') := fun k => by
  obtain ⟨C, hC, h⟩ := h k
  obtain ⟨C', hC', h'⟩ := h' k
  refine ⟨C + C', add_nonneg hC hC', fun u => ?_⟩
  rw [add_mul]
  exact (smallJet_add_le _ _ _ _ _).trans (add_le_add (h u) (h' u))

theorem lineOrder_zero : LineOrder p D d (0 : A →ₗ[ℝ] A) := fun k => ⟨0, le_rfl, fun u => by
  have h := smallJet_smul p D k (0 : ℝ) (0 : A)
  rw [zero_smul, abs_zero, zero_mul] at h
  rw [LinearMap.zero_apply, zero_mul, h]⟩

theorem LineOrder.sum {ι : Type*} (s : Finset ι) {W : ι → A →ₗ[ℝ] A} (h : ∀ i ∈ s, LineOrder p D d (W i)) :
    LineOrder p D d (∑ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact lineOrder_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A differential operator of second order in the fields, with coefficients in the algebra, is of
order two. -/
theorem LineMultiplier.second_order (hp : LineMultiplier p) (e₂ : I → I → A) (e₁ : I → A) (e₀ : A) :
    LineOrder p D 2 (∑ k, ∑ n, LinearMap.mulLeft ℝ (e₂ k n) ∘ₗ (D k).toLinearMap ∘ₗ (D n).toLinearMap +
      ∑ k, LinearMap.mulLeft ℝ (e₁ k) ∘ₗ (D k).toLinearMap + LinearMap.mulLeft ℝ e₀) :=
  ((LineOrder.sum _ fun k _ => LineOrder.sum _ fun n _ => ((hp.order (e₂ k n)).comp
    ((lineOrder_field k).comp (lineOrder_field n))).mono (by norm_num)).add
      (LineOrder.sum _ fun k _ => ((hp.order (e₁ k)).comp (lineOrder_field k)).mono (by norm_num))).add
        ((hp.order e₀).mono (by norm_num))

end Order

/-- The multiplication by smooth functions is bounded in `L²` of a finite measure with compact support. -/
theorem lineMultiplier_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ : Measure E} (hμ : ∀ f : joinedSmoothAlgebra E, MemLp (f : E → ℝ) 2 μ) {Q : Set E}
    (hQ : IsCompact Q) (hμQ : ∀ᵐ w ∂μ, w ∈ Q) : LineMultiplier (joinedWeightedSeminorm hμ) := fun a => by
  obtain ⟨M, hM⟩ := hQ.exists_bound_of_continuousOn (joinedSmoothAlgebra_contDiff a).continuous.continuousOn
  exact ⟨max M 0, le_max_right _ _, fun u => joinedWeightedSeminorm_mul_le hμ a u
    (hμQ.mono fun w hw => (hM w hw).trans (le_max_left _ _))⟩

section Sandwich

variable {A I : Type*} [CommRing A] [Algebra ℝ A] [Fintype I] {D : I → Derivation ℝ A A}
  {per : A → Prop} {av : ℝ → A →ₗ[ℝ] A} {V : A →ₗ[ℝ] A} {p₀ p₁ p₂ p₃ : Seminorm ℝ A} {s₀ : ℝ}

/-- Let `V` be of second order in the seminorm `p₁` and let the seminorm `p₃` of `V u` be bounded by `p₁`.
If the average of width `τ` is bounded with all derivatives by the function itself, from `p₃` to `p₀` and
from `p₂` to `p₁`, then so is `av ∘ V ∘ av`, from `p₂` to `p₀`. The bounds hold for the functions in the class
`per`, which is preserved by `av` and `V`. -/
theorem lineSandwich_smooth {τ : ℝ} (hav : ∀ u, per u → per (av τ u)) (hV : ∀ u, per u → per (V u))
    (h₀ : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, per u → smallJet p₀ D k (av τ u) ≤ C * p₃ u)
    (h₁ : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, per u → smallJet p₁ D k (av τ u) ≤ C * p₂ u)
    (hord : LineOrder p₁ D 2 V) (hsupp : ∀ u, p₃ (V u) ≤ p₁ (V u)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, per u → smallJet p₀ D k (av τ (V (av τ u))) ≤ C * p₂ u := by
  obtain ⟨C₀, hC₀, h₀⟩ := h₀ k
  obtain ⟨C₁, hC₁, h₁⟩ := h₁ 2
  obtain ⟨C, hC, hord⟩ := hord 0
  refine ⟨C₀ * (C * C₁), by positivity, fun u hu => ?_⟩
  rw [mul_assoc, mul_assoc]
  refine (h₀ _ (hV _ (hav u hu))).trans (mul_le_mul_of_nonneg_left ((hsupp _).trans ?_) hC₀)
  exact (hord (av τ u)).trans (mul_le_mul_of_nonneg_left (h₁ u hu) hC)

/-- Let `V` be of second order in the seminorm `p₁`, let `p₀ (V u)` be bounded by `p₁ (V u)` and let
the first derivatives of `V u` in `p₃` be bounded by those in `p₁`. If the averages of widths `0 ≤ τ
≤ s₀` are uniformly bounded with their derivatives from `p₂` to `p₁`, and differ from the identity
by `O(τ)` with a loss of one derivative, from `p₃` to `p₀` and from `p₂` to `p₁`, then `av ∘ V ∘ av
- V` is `O(τ)` from the derivatives of order at most three in `p₂` to `p₀`. -/
theorem lineSandwich_sub (hav : ∀ τ ∈ Set.Icc 0 s₀, ∀ u, per u → per (av τ u)) (hV : ∀ u, per u → per (V u))
    (h₀ : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀, ∀ u, per u → p₀ (av τ u - u) ≤ C * τ * smallJet p₃ D 1 u)
    (h₁ : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀, ∀ u, per u →
      smallJet p₁ D 3 (av τ u) ≤ C * smallJet p₂ D 3 u)
    (h₂ : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀, ∀ u, per u →
      smallJet p₁ D 2 (av τ u - u) ≤ C * τ * smallJet p₂ D 3 u)
    (hord : LineOrder p₁ D 2 V) (hsupp : ∀ u, p₀ (V u) ≤ p₁ (V u))
    (hsupp' : ∀ u, smallJet p₃ D 1 (V u) ≤ smallJet p₁ D 1 (V u)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Set.Icc 0 s₀, ∀ u, per u →
      p₀ (av τ (V (av τ u)) - V u) ≤ C * τ * smallJet p₂ D 3 u := by
  obtain ⟨C₀, hC₀, h₀⟩ := h₀
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  obtain ⟨B₀, hB₀, hord₀⟩ := hord 0
  obtain ⟨B₁, hB₁, hord₁⟩ := hord 1
  refine ⟨C₀ * (B₁ * C₁) + B₀ * C₂, by positivity, fun τ hτ u hu => ?_⟩
  have hτ₀ := hτ.1
  have e : av τ (V (av τ u)) - V u = (av τ (V (av τ u)) - V (av τ u)) + V (av τ u - u) := by
    rw [map_sub]
    abel
  have k₁ : p₀ (av τ (V (av τ u)) - V (av τ u)) ≤ C₀ * τ * (B₁ * (C₁ * smallJet p₂ D 3 u)) := by
    refine (h₀ τ hτ _ (hV _ (hav τ hτ u hu))).trans (mul_le_mul_of_nonneg_left ((hsupp' _).trans ?_)
      (mul_nonneg hC₀ hτ₀))
    exact (hord₁ (av τ u)).trans (mul_le_mul_of_nonneg_left (h₁ τ hτ u hu) hB₁)
  have k₂ : p₀ (V (av τ u - u)) ≤ B₀ * (C₂ * τ * smallJet p₂ D 3 u) :=
    (hsupp _).trans ((hord₀ _).trans (mul_le_mul_of_nonneg_left (h₂ τ hτ u hu) hB₀))
  rw [e]
  refine (map_add_le_add p₀ _ _).trans ((add_le_add k₁ k₂).trans (le_of_eq ?_))
  ring

end Sandwich

end NLW
