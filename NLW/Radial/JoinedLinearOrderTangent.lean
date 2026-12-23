module

public import NLW.Radial.JoinedLinearDefsTame
public import NLW.Radial.JoinedLinearOrderJet
public import NLW.Radial.JoinedLinearDefsMaps

import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives along the unit sphere of the outer representation

Section 5.1. The outer variables are `(x, Θ, y)` with `|y| = 1`. The fields `∂_x`, the torus
derivatives and the scaled rotations are tangent to the set `x ∈ U`, `|y| = 1`, so for open `U` the
derivatives along these fields at a point of the set depend only on the values there. The file also
bounds the derivatives along these fields of the functions of `x` and of the coordinates `y_i`.
-/

public section

open Finset Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The points `(x, Θ, y)` with `x ∈ U` and `|y| = 1`. -/
@[expose] def joinedLinearOrderLocus (U : Set ℝ) : Set Outer := {z | z.1 ∈ U ∧ ‖z.2.2‖ = 1}

private theorem inner_rotation (i : Fin 3) (y : Space) : ⟪y, joinedRotation i y⟫_ℝ = 0 := by
  fin_cases i <;> simp [joinedRotation, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- A rotation field is the velocity of a curve on the unit sphere. -/
private theorem hasDerivAt_curve {y w : Space} (hy : ‖y‖ = 1) (hw : ⟪y, w⟫_ℝ = 0) :
    HasDerivAt (fun t : ℝ => ‖y + t • w‖⁻¹ • (y + t • w)) w 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have h₀ : y + (0 : ℝ) • w = y := by rw [zero_smul, add_zero]
  have hy₀ : y ≠ 0 := by
    rintro rfl
    simp at hy
  have h₂ : HasDerivAt (fun t : ℝ => ‖y + t • w‖ ^ 2) 0 0 := by
    have h := h₁.norm_sq
    rw [h₀, hw, mul_zero] at h
    exact h
  have h₃ : HasDerivAt (fun t : ℝ => ‖y + t • w‖) 0 0 := by
    have h := h₂.sqrt (by rw [h₀, hy]; norm_num)
    rw [zero_div] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have h₄ := (h₃.inv (by rw [h₀, hy]; exact one_ne_zero)).smul h₁
  rw [h₀, hy, neg_zero, zero_div, zero_smul, add_zero] at h₄
  refine h₄.congr_deriv ?_
  change ‖y + (0 : ℝ) • w‖⁻¹ • w = w
  rw [h₀, hy, inv_one, one_smul]

variable {S : ℝ}

/-- The letters of the outer interval preserve the functions which vanish on the unit sphere over
an open set of `x`. -/
theorem joinedLinearOrder_letter_eq_zero {U : Set ℝ} (hU : IsOpen U) {u : Smooth}
    (hu : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = 0) (j : Option Letters) :
    ∀ z ∈ joinedLinearOrderLocus U,
      ((j.elim joinedSmoothRadial (joinedSmoothLetter S) : Derivation ℝ Smooth Smooth) u :
        Outer → ℝ) z = 0 := by
  rintro ⟨x, Θ, y⟩ ⟨hx, hy⟩
  have hd := ((joinedSmoothAlgebra_contDiff u).differentiable (by simp) (x, Θ, y)).hasFDerivAt
  -- a curve in the set with the velocity of the field
  have key {γ : ℝ → Outer} {w : Outer} (hγ : HasDerivAt γ w 0) (h₀ : γ 0 = (x, Θ, y))
      (hmem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ joinedLinearOrderLocus U) :
      fderiv ℝ (u : Outer → ℝ) (x, Θ, y) w = 0 := by
    rw [← h₀] at hd ⊢
    have h₁ := hd.comp_hasDerivAt (0 : ℝ) hγ
    have h₂ : (u : Outer → ℝ) ∘ γ =ᶠ[𝓝 0] fun _ => 0 := hmem.mono fun t ht => hu _ ht
    exact h₁.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h₂)
  rcases j with _ | i | i
  · have h₁ : HasDerivAt (fun t : ℝ => ((x + t, Θ, y) : Outer)) (1, 0, 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add x).prodMk (hasDerivAt_const _ _)
    have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), x + t ∈ U :=
      (continuous_const.add continuous_id).continuousAt.eventually_mem
        (by simpa using hU.mem_nhds hx)
    have h := key h₁ (by simp) (h₂.mono fun t ht => ⟨ht, hy⟩)
    change fderiv ℝ (u : Outer → ℝ) (x, Θ, y) ((1, 0, 0) + 0) = 0
    rwa [add_zero]
  · have h₁ : HasDerivAt (fun t : ℝ => ((x, Θ + t • (if i = 0 then (1, 0) else (0, 1)), y) : Outer))
        (0, (if i = 0 then (1, 0) else (0, 1)), 0) 0 :=
      (hasDerivAt_const _ _).prodMk (HasDerivAt.prodMk (by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (if i = 0 then ((1 : ℝ), (0 : ℝ)) else (0, 1))).const_add Θ) (hasDerivAt_const _ _))
    have h := key h₁ (by simp) (Filter.Eventually.of_forall fun t => ⟨hx, hy⟩)
    change fderiv ℝ (u : Outer → ℝ) (x, Θ, y) ((0, (if i = 0 then (1, 0) else (0, 1)), 0) + 0) = 0
    rwa [add_zero]
  · have hw : ⟪y, S⁻¹ • joinedRotation i y⟫_ℝ = 0 := by
      rw [inner_smul_right, inner_rotation, mul_zero]
    have h₁ : HasDerivAt (fun t : ℝ => ((x, Θ, ‖y + t • S⁻¹ • joinedRotation i y‖⁻¹ •
        (y + t • S⁻¹ • joinedRotation i y)) : Outer)) (0, 0, S⁻¹ • joinedRotation i y) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_curve hy hw))
    have h₂ : ∀ t : ℝ, ‖‖y + t • S⁻¹ • joinedRotation i y‖⁻¹ • (y + t • S⁻¹ • joinedRotation i y)‖ = 1 := by
      intro t
      have h₃ : y + t • S⁻¹ • joinedRotation i y ≠ 0 := by
        intro h₃
        have h₄ : ⟪y, y + t • S⁻¹ • joinedRotation i y⟫_ℝ = 1 := by
          rw [inner_add_right, real_inner_smul_right, hw, mul_zero, add_zero,
            real_inner_self_eq_norm_sq, show ‖y‖ = 1 from hy, one_pow]
        rw [h₃, inner_zero_right] at h₄
        exact zero_ne_one h₄
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h₃)]
    have h := key h₁ (by simp [hy]) (Filter.Eventually.of_forall fun t => ⟨hx, h₂ t⟩)
    change fderiv ℝ (u : Outer → ℝ) (x, Θ, y) (0 + joinedOuterRotation S i (x, Θ, y)) = 0
    rwa [zero_add, joinedOuterRotation_apply]

/-- The letters `∂_x`, the torus derivatives and the rotations divided by `S`. -/
@[expose] noncomputable def joinedLinearOrderLetter (S : ℝ) (j : Option Letters) :
    Derivation ℝ Smooth Smooth := j.elim joinedSmoothRadial (joinedSmoothLetter S)

theorem JoinedParams.outerLetter_eq (q : JoinedParams) : q.outerLetter = joinedLinearOrderLetter q.S := by
  funext j
  cases j <;> rfl

/-- The derivatives at a point of the set depend only on the values on the set. -/
theorem joinedLinearOrder_jet_congr {U : Set ℝ} (hU : IsOpen U) {z : Outer}
    (hz : z ∈ joinedLinearOrderLocus U) (n : ℕ) {u u' : Smooth}
    (h : ∀ z ∈ joinedLinearOrderLocus U, (u : Outer → ℝ) z = (u' : Outer → ℝ) z) :
    smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n u =
      smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) n u' := by
  have h₀ : joinedLinearPoint z u = joinedLinearPoint z u' := congrArg abs (h z hz)
  induction n generalizing u u' with
  | zero => exact h₀
  | succ n ih =>
    have h₁ (j : Option Letters) : ∀ z ∈ joinedLinearOrderLocus U,
        (joinedLinearOrderLetter S j u : Outer → ℝ) z =
          (joinedLinearOrderLetter S j u' : Outer → ℝ) z := fun z hz => by
      have h₂ := joinedLinearOrder_letter_eq_zero (S := S) hU (u := u - u')
        (fun z hz => sub_eq_zero.2 (h z hz)) j z hz
      rw [map_sub] at h₂
      exact sub_eq_zero.1 h₂
    exact congrArg₂ (· + ·) h₀ (Finset.sum_congr rfl fun j _ =>
      ih (h₁ j) (congrArg abs (h₁ j z hz)))

section Coefficients

private theorem jet_zero_of_letters {p : Seminorm ℝ Smooth} (n : ℕ) :
    smallJet p (joinedLinearOrderLetter S) n 0 = 0 := smallJet_zero _ _ _

/-- The derivatives of a function of `x` are its derivatives in `x`. -/
theorem joinedLinearOrder_jet_radial {m : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {z : Outer} {Λ : ℝ}
    (h : JoinedJetLe m g z.1 Λ) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
      (joinedSmoothRadialFunction g hg) ≤ (m + 1) * Λ := by
  induction m generalizing g with
  | zero =>
    have h₁ := h.le 0 le_rfl
    rw [iteratedDeriv_zero] at h₁
    rw [Nat.cast_zero, zero_add, one_mul]
    exact h₁
  | succ m ih =>
    have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
    have h₁ : joinedSmoothRadial (joinedSmoothRadialFunction g hg) =
        joinedSmoothRadialFunction (deriv g) hg' := by
      refine Subtype.ext <| funext fun y => ?_
      have h₂ := derivationPower_radialFunction_apply g hg 1 y
      rw [iteratedDeriv_one] at h₂
      exact h₂
    have h₂ : JoinedJetLe m (deriv g) z.1 Λ := ⟨hg'.contDiffAt, fun i hi => by
      have h₃ := h.le (i + 1) (by omega)
      rwa [iteratedDeriv_succ'] at h₃⟩
    have h₃ := h.le 0 (Nat.zero_le _)
    rw [iteratedDeriv_zero] at h₃
    have h₄ : ∑ j, smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedLinearOrderLetter S j (joinedSmoothRadialFunction g hg)) =
          smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
            (joinedSmoothRadialFunction (deriv g) hg') := by
      rw [Fintype.sum_option, ← h₁]
      refine add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)
      change smallJet _ _ _ (joinedSmoothLetter S j (joinedSmoothRadialFunction g hg)) = 0
      rw [joinedSmoothLetter_radialFunction, smallJet_zero]
    change |g z.1| + _ ≤ _
    rw [h₄]
    push_cast
    linarith only [h₃, ih hg' h₂]

/-- The coordinate `y_i` as a function of the outer variables. -/
@[expose] noncomputable def joinedLinearOrderCoordinate (i : Fin 3) : Smooth :=
  ⟨fun z => z.2.2 i, mem_joinedSmoothAlgebra
    ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ).contDiff.comp
      (contDiff_snd.comp contDiff_snd))⟩

private theorem fderiv_coordinate (i : Fin 3) (z v : Outer) :
    fderiv ℝ (joinedLinearOrderCoordinate i : Outer → ℝ) z v = v.2.2 i := by
  let L : Outer →L[ℝ] ℝ := (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i : Space →L[ℝ] ℝ) ∘L
    ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space ∘L ContinuousLinearMap.snd ℝ ℝ Cell
  exact congrArg (fun T : Outer →L[ℝ] ℝ => T v) (L.hasFDerivAt (x := z)).fderiv

private theorem radial_coordinate (i : Fin 3) : joinedSmoothRadial (joinedLinearOrderCoordinate i) = 0 :=
  Subtype.ext <| funext fun z => by
    change fderiv ℝ (joinedLinearOrderCoordinate i : Outer → ℝ) z ((1, 0, 0) + 0) = 0
    rw [fderiv_coordinate, add_zero]
    rfl

private theorem torus_coordinate (k : Fin 2) (i : Fin 3) :
    joinedSmoothLetter S (Sum.inl k) (joinedLinearOrderCoordinate i) = 0 :=
  Subtype.ext <| funext fun z => by
    change fderiv ℝ (joinedLinearOrderCoordinate i : Outer → ℝ) z
      ((0, (if k = 0 then (1, 0) else (0, 1)), 0) + 0) = 0
    rw [fderiv_coordinate, add_zero]
    rfl

private theorem rotation_coordinate (k i : Fin 3) :
    joinedSmoothLetter S (Sum.inr k) (joinedLinearOrderCoordinate i) =
      S⁻¹ • ((if k + 1 = i then (1 : ℝ) else 0) • joinedLinearOrderCoordinate k -
        (if k = i then (1 : ℝ) else 0) • joinedLinearOrderCoordinate (k + 1)) :=
  Subtype.ext <| funext fun z => by
    change fderiv ℝ (joinedLinearOrderCoordinate i : Outer → ℝ) z (0 + joinedOuterRotation S k z) =
      S⁻¹ * ((if k + 1 = i then (1 : ℝ) else 0) * z.2.2 k -
        (if k = i then (1 : ℝ) else 0) * z.2.2 (k + 1))
    rw [fderiv_coordinate, zero_add, joinedOuterRotation_apply]
    change S⁻¹ * (joinedRotation k z.2.2) i = _
    congr 1
    fin_cases k <;> fin_cases i <;> simp [joinedRotation]

/-- The derivatives of the coordinates on the unit sphere, for `S ≥ 1`. -/
theorem joinedLinearOrder_jet_coordinate (hS : 1 ≤ S) (m : ℕ) (i : Fin 3) {z : Outer}
    (hz : ‖z.2.2‖ = 1) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
      (joinedLinearOrderCoordinate i) ≤ 7 ^ m := by
  have hval (i : Fin 3) : joinedLinearPoint z (joinedLinearOrderCoordinate i) ≤ 1 := by
    have h := PiLp.norm_apply_le z.2.2 i
    rw [hz] at h
    exact h
  induction m generalizing i with
  | zero =>
    rw [pow_zero]
    exact hval i
  | succ m ih =>
    have hi : |S⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (inv_nonneg.2 (zero_le_one.trans hS))]
      exact inv_le_one_of_one_le₀ hS
    have h7 : (1 : ℝ) ≤ 7 ^ m := one_le_pow₀ (by norm_num)
    have hstep (k : Fin 3) : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedSmoothLetter S (Sum.inr k) (joinedLinearOrderCoordinate i)) ≤ 2 * 7 ^ m := by
      rw [rotation_coordinate, smallJet_smul]
      have hite (P : Prop) [Decidable P] (j : Fin 3) :
          smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
            ((if P then (1 : ℝ) else 0) • joinedLinearOrderCoordinate j) ≤ 7 ^ m := by
        rw [smallJet_smul]
        split_ifs
        · rw [abs_one, one_mul]
          exact ih j
        · rw [abs_zero, zero_mul]
          exact zero_le_one.trans h7
      have h₁ : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
          ((if k + 1 = i then (1 : ℝ) else 0) • joinedLinearOrderCoordinate k -
            (if k = i then (1 : ℝ) else 0) • joinedLinearOrderCoordinate (k + 1)) ≤ 7 ^ m + 7 ^ m := by
        rw [sub_eq_add_neg, ← neg_one_smul ℝ ((if k = i then (1 : ℝ) else 0) • _)]
        refine (smallJet_add_le _ _ _ _ _).trans (add_le_add (hite _ k) ?_)
        rw [smallJet_smul, abs_neg, abs_one, one_mul]
        exact hite _ (k + 1)
      refine (mul_le_of_le_one_left (smallJet_nonneg _ _ _ _) hi).trans (h₁.trans_eq ?_)
      ring
    change joinedLinearPoint z _ + ∑ j, _ ≤ _
    rw [Fintype.sum_option, Fintype.sum_sum_type]
    have h₀ : ∑ k : Fin 2, smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedLinearOrderLetter S (some (Sum.inl k)) (joinedLinearOrderCoordinate i)) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        change smallJet _ _ _ (joinedSmoothLetter S (Sum.inl k) _) = 0
        rw [torus_coordinate, smallJet_zero]
    have h₁ : smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedLinearOrderLetter S none (joinedLinearOrderCoordinate i)) = 0 := by
      change smallJet _ _ _ (joinedSmoothRadial _) = 0
      rw [radial_coordinate, smallJet_zero]
    have h₂ : ∑ k : Fin 3, smallJet (joinedLinearPoint z) (joinedLinearOrderLetter S) m
        (joinedLinearOrderLetter S (some (Sum.inr k)) (joinedLinearOrderCoordinate i)) ≤
          3 * (2 * 7 ^ m) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hstep k).trans_eq ?_
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [h₀, h₁, zero_add, zero_add, pow_succ]
    linarith only [hval i, h₂, h7]

end Coefficients

end NLW
