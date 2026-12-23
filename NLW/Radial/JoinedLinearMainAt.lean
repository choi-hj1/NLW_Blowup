module

public import NLW.Radial.JoinedLinearMainSolve
import NLW.Radial.JoinedLinearDefsBound
import NLW.Radial.JoinedLinearDefsInjective
import NLW.Radial.JoinedLinearMainLimit

/-! # The solver for a small operator which is a limit of smooth ones

Proposition 5.3, for small operators with coefficients of finite regularity, as they occur in the
iteration (6.1). At fixed parameters such an operator enters only as a bounded operator `A` from the
fields of order `32` to the slots of order zero of the sources. Let `A` be a limit in norm of
operators with smooth coefficients, and let the solvers `JoinedLinear` exist for these with one
loss. Then there is a bounded solver for the limiting operator with the same loss for every weight:
its equation is asserted for sources of the orders `32 ≤ j ≤ m`, among the slots of order zero, and
on order zero it is the bounded extension by density. The operator with smooth coefficients is the
partitioned operator `q.operator`. -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell

namespace JoinedParams

/-- The small operator with smooth coefficients on the fields of order `32`, among the slots of
order zero. It is the bounded extension of the small part of the partitioned operator, in both
representations, and does not contain the large coefficient. -/
@[expose] noncomputable def smallField (q : JoinedParams) (E : JoinedSmallOperator)
    (i₀ : Option UnitSphere) : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀ :=
  q.closedOperator (q.coefficientPart 0 E 0 0) 32 i₀

/-- The partitioned operator on the fields of order `32`, among the slots of order zero, with the
large coefficient `P₁` and the small part `A`. -/
@[expose] noncomputable def fieldOperator (q : JoinedParams) (P₁ : Smooth) (i₀ : Option UnitSphere)
    (A : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀) : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀ :=
  (q.lowerSourceSlots (Nat.zero_le 31) i₀).comp (q.operator P₁ 0 32 i₀) + A

end JoinedParams

/-- Proposition 5.3: the conclusion for fixed parameters, as data, for a small part `A` which is a
bounded operator from the fields of order `32` to the slots of order zero: the conclusion for fixed
parameters, as data, for a small part `A` which is a bounded operator from the fields of order `32`
to the slots of order zero. The fields and estimates are those of `JoinedLinear`. The equation is
asserted for sources of the orders `32 ≤ j ≤ m`, among the slots of order zero, where `A` is
defined. No existence is asserted here. -/
structure JoinedLinearAt (q : JoinedParams) (P₁ : Smooth) (m c : ℕ) (i₀ : Option UnitSphere)
    (A : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀) where
  le_order : 32 ≤ m
  /-- The inverse on the sources of order `j`. -/
  solve : ∀ j : ℕ, q.Source j i₀ →L[ℝ] q.Field j i₀
  solve_le : ∀ j : ℕ, (j = 0 ∨ 32 ≤ j) → j ≤ m → ∀ (i : Option UnitSphere) (h : q.Source j i₀),
    q.fieldNorm i (solve j h : q.FieldSlots j i₀) ≤
      q.ε⁻¹ ^ c * q.sourceNorm i (h : q.SourceSlots j i₀)
  solve_eq : ∀ (j : ℕ) (hj : 32 ≤ j), j ≤ m → ∀ h : q.Source j i₀,
    q.fieldOperator P₁ i₀ A (q.lowerField hj i₀ (solve j h)) =
      (q.lowerSource (Nat.zero_le j) i₀ h : q.SourceSlots 0 i₀)
  solve_lower : ∀ j : ℕ, 32 ≤ j → j ≤ m → ∀ h : q.Source j i₀,
    q.lowerField (Nat.zero_le j) i₀ (solve j h) = solve 0 (q.lowerSource (Nat.zero_le j) i₀ h)
  apriori : ∀ (u : q.Field 32 i₀) (i : Option UnitSphere),
    q.fieldNorm i (q.lowerField (Nat.zero_le 32) i₀ u : q.FieldSlots 0 i₀) ≤
      q.ε⁻¹ ^ c * q.sourceNorm i (q.fieldOperator P₁ i₀ A u)

namespace JoinedParams

variable {q : JoinedParams} {i₀ : Option UnitSphere} {P₁ : Smooth} {m c : ℕ}

private theorem isJetBounded_coefficientPart (q : JoinedParams) (E : JoinedSmallOperator)
    (i₀ : Option UnitSphere) : q.IsJetBounded (q.coefficientPart 0 E 0 0) 32 i₀ := by
  have h := (q.isJetBounded_smoothOperator 0 E (j := 32) (by norm_num) i₀).sub
    (q.isJetBounded_smoothOperator 0 0 (j := 32) (by norm_num) i₀)
  have h₁ : q.smoothOperator 0 E 0 0 - q.smoothOperator 0 0 0 0 = q.coefficientPart 0 E 0 0 :=
    LinearMap.ext fun z => by
      rw [LinearMap.sub_apply, q.smoothOperator_eq_add 0 E, add_sub_cancel_left]
  rwa [h₁] at h

/-- For smooth coefficients the operator with the small part `smallField` is the partitioned
operator `q.operator P₁ E`, lowered to order zero. For `κ ≥ K` it is given by the first formula in
(5.8) if the two formulas of `E` agree on the overlap (`JoinedSmallOperator.LineTransition q`;
theorem `lineOperator_ball` in `NLW.Acoustic.JoinedLinearLineOperator`). -/
theorem fieldOperator_smallField (q : JoinedParams) (P₁ : Smooth) (E : JoinedSmallOperator)
    (i₀ : Option UnitSphere) : q.fieldOperator P₁ i₀ (q.smallField E i₀) =
      (q.lowerSourceSlots (Nat.zero_le 31) i₀).comp (q.operator P₁ E 32 i₀) :=
  field_clm_ext fun z => by
    have h₁ : q.smoothOperator P₁ E 0 0 z =
        q.smoothOperator P₁ 0 0 0 z + q.coefficientPart 0 E 0 0 z := by
      have h₂ : (0 + E : JoinedSmallOperator) = E := by
        obtain ⟨a₂, a₁, a₀, b₂, b₁, b₀⟩ := E
        change JoinedSmallOperator.mk (fun k n => 0 + a₂ k n) (fun k => 0 + a₁ k) (0 + a₀)
          (fun k n => 0 + b₂ k n) (fun k => 0 + b₁ k) (0 + b₀) = _
        simp only [zero_add]
      have h₄ := q.coefficientPart_add P₁ 0 0 E 0 0 z
      rw [add_zero, h₂] at h₄
      rw [q.smoothOperator_eq_add P₁ E, h₄, q.smoothOperator_eq_add P₁ 0, add_assoc]
    have h₃ (E : JoinedSmallOperator) : q.lowerSourceSlots (Nat.zero_le 31) i₀
        (q.operator P₁ E 32 i₀ (q.baseField 32 i₀ z)) =
          q.sourceJet 0 i₀ (q.smoothOperator P₁ E 0 0 z) := by
      refine (closedOperator_smoothOperator q P₁ E (by norm_num : 1 ≤ 32) i₀ _).symm.trans ?_
      exact closedOperator_baseField (q.isJetBounded_smoothOperator P₁ E (by norm_num) i₀) z
    change q.lowerSourceSlots (Nat.zero_le 31) i₀
      (q.operator P₁ 0 32 i₀ (q.baseField 32 i₀ z)) +
        q.smallField E i₀ (q.baseField 32 i₀ z) = _
    refine Eq.trans ?_ (h₃ E).symm
    rw [h₃, smallField, closedOperator_baseField (q.isJetBounded_coefficientPart E i₀), h₁, map_add]

end JoinedParams

open JoinedParams

/-- The equation of `JoinedLinear` of order `j`, read through the fields of order `32` among the
slots of order zero. -/
private theorem JoinedLinear.lower_solve_eq {q : JoinedParams} {i₀ : Option UnitSphere}
    {P₁ : Smooth} {m c : ℕ} {E : JoinedSmallOperator} (T : JoinedLinear q P₁ E m c i₀) {j : ℕ}
    (hj : 32 ≤ j) (hjm : j ≤ m) (g : q.Source j i₀) : q.lowerSourceSlots (Nat.zero_le 31) i₀
      (q.operator P₁ E 32 i₀ (q.lowerField hj i₀ (T.solve j g))) =
        q.lowerSourceSlots (Nat.zero_le j) i₀ g := by
  have hj₁ : 1 ≤ j := by omega
  have h₁ := closedOperator_smoothOperator q P₁ E (by norm_num : 1 ≤ 32) i₀
    (q.lowerField hj i₀ (T.solve j g))
  have h₂ := closedOperator_smoothOperator q P₁ E hj₁ i₀ (T.solve j g)
  have h₃ := closedOperator_lowerField hj (q.isJetBounded_smoothOperator P₁ E hj₁ i₀)
    (q.isJetBounded_smoothOperator P₁ E (by norm_num) i₀) (T.solve j g)
  refine h₁.symm.trans ((h₃.trans h₂).trans ?_)
  rw [T.solve_eq j hj hjm g]
  exact congrArg (fun x : q.Source 0 i₀ => (x : q.SourceSlots 0 i₀))
    (lowerSource_lowerSource (Nat.sub_le j 1) (Nat.zero_le (j - 1)) g)

/-- Proposition 5.3, for a limit of smooth coefficients at fixed parameters. If the small parts of
the operators `E n` converge in norm to `A`, from the fields of order `32` to the slots of order
zero, `32 ≤ m`, and the solvers `JoinedLinear` exist for the operators `E n` with the loss `ε ^
(-c)`, then there is a bounded solver `JoinedLinearAt` for `A` with the same loss. Its equation is
asserted at the orders `32` to `m`; on order zero it is the bounded extension by density. -/
theorem nonempty_joinedLinearAt_of_tendsto {q : JoinedParams} {i₀ : Option UnitSphere} {P₁ : Smooth}
    {m c : ℕ} (hm : 32 ≤ m) {ι : Type*} {l : Filter ι} [l.NeBot] {E : ι → JoinedSmallOperator}
    {A : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀}
    (hA : Tendsto (fun n => q.smallField (E n) i₀) l (𝓝 A))
    (h : ∀ᶠ n in l, Nonempty (JoinedLinear q P₁ (E n) m c i₀)) :
    Nonempty (JoinedLinearAt q P₁ m c i₀ A) := by
  classical
  have hC₀ : 0 ≤ q.ε⁻¹ ^ c := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
  let L (n : ι) : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀ :=
    q.fieldOperator P₁ i₀ (q.smallField (E n) i₀)
  have hLn (n : ι) (u : q.Field 32 i₀) : L n u =
      q.lowerSourceSlots (Nat.zero_le 31) i₀ (q.operator P₁ (E n) 32 i₀ u) :=
    congrArg (fun B : q.Field 32 i₀ →L[ℝ] q.SourceSlots 0 i₀ => B u)
      (q.fieldOperator_smallField P₁ (E n) i₀)
  have hL : Tendsto L l (𝓝 (q.fieldOperator P₁ i₀ A)) := tendsto_const_nhds.add hA
  -- the estimate of order zero in the limit
  have hap (i : Option UnitSphere) (u : q.Field 32 i₀) :
      q.fieldNorm i (q.lowerField (Nat.zero_le 32) i₀ u : q.FieldSlots 0 i₀) ≤
        q.ε⁻¹ ^ c * q.sourceNorm i (q.fieldOperator P₁ i₀ A u) := by
    have h₁ : Tendsto (fun n => L n u) l (𝓝 (q.fieldOperator P₁ i₀ A u)) :=
      ((ContinuousLinearMap.apply ℝ (q.SourceSlots 0 i₀) u).continuous.tendsto _).comp hL
    refine ge_of_tendsto ((((q.continuous_slotNorm i).tendsto _).comp h₁).const_mul (q.ε⁻¹ ^ c)) ?_
    filter_upwards [h] with n hn
    obtain ⟨T⟩ := hn
    have h₂ := T.apriori 32 (by norm_num) hm u i
    rwa [← hLn] at h₂
  -- the solution operators of each order in the limit
  have hex (j : ℕ) (hj : 32 ≤ j) (hjm : j ≤ m) : ∃ S : q.Source j i₀ →L[ℝ] q.Field j i₀,
      (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S g : q.FieldSlots j i₀) ≤
        q.ε⁻¹ ^ c * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
      ∀ g : q.Source j i₀, (q.fieldOperator P₁ i₀ A).comp (q.lowerField hj i₀) (S g) =
        q.lowerSourceSlots (Nat.zero_le j) i₀ g := by
    have h₁ : ∀ᶠ n in l, ∃ S : q.Source j i₀ →L[ℝ] q.Field j i₀,
        (∀ (i : Option UnitSphere) (g : q.Source j i₀), q.fieldNorm i (S g : q.FieldSlots j i₀) ≤
          q.ε⁻¹ ^ c * q.sourceNorm i (g : q.SourceSlots j i₀)) ∧
        ∀ g : q.Source j i₀, (L n).comp (q.lowerField hj i₀) (S g) =
          q.lowerSourceSlots (Nat.zero_le j) i₀ g :=
      h.mono fun n hn => by
        obtain ⟨T⟩ := hn
        exact ⟨T.solve j, T.solve_le j (Or.inr hj) hjm, fun g =>
          (hLn n _).trans (T.lower_solve_eq hj hjm g)⟩
    obtain ⟨S, hS⟩ := h₁.choice
    refine exists_solve_limit (l := l) (S := S) (L := fun n => (L n).comp (q.lowerField hj i₀)) hC₀
      (hS.mono fun n h => h.1) (hS.mono fun n h => h.2) ?_
    exact ((ContinuousLinearMap.compL ℝ (q.Field j i₀) (q.Field 32 i₀) (q.SourceSlots 0 i₀)).flip
      (q.lowerField hj i₀)).continuous.tendsto _ |>.comp hL
  let L' (j : ℕ) : q.Field j i₀ →L[ℝ] q.SourceSlots 0 i₀ :=
    if hj : 32 ≤ j then (q.fieldOperator P₁ i₀ A).comp (q.lowerField hj i₀) else 0
  have hL' {j : ℕ} (hj : 32 ≤ j) (u : q.Field j i₀) :
      L' j u = q.fieldOperator P₁ i₀ A (q.lowerField hj i₀ u) := by
    simp only [L', dite_eq_left hj]
    rfl
  have hrefl (u : q.Field 32 i₀) : q.lowerField le_rfl i₀ u = u :=
    q.lowerField_injective (le_refl 32) i₀ (lowerField_lowerField le_rfl le_rfl u)
  obtain ⟨solve, h₁, h₂, h₃⟩ := exists_compatible_solve (q := q) (i₀ := i₀) (j₀ := 32)
    (by norm_num) hm hC₀ (L := L')
    (fun j hj _ u => by rw [hL' le_rfl, hL' hj, hrefl])
    (fun i u => by
      rw [hL' le_rfl, hrefl]
      exact hap i u)
    (fun j hj hjm => by
      obtain ⟨S, hS, hS'⟩ := hex j hj hjm
      exact ⟨S, hS, fun g => (hL' hj _).trans (hS' g)⟩)
  exact ⟨⟨hm, solve, h₁, fun j hj hjm g => (hL' hj _).symm.trans (h₂ j hj hjm g), h₃,
    fun u i => hap i u⟩⟩

end NLW
