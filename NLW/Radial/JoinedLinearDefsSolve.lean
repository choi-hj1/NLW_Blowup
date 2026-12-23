module

public import NLW.Radial.JoinedLinearDefsOperator

/-! # The inverse of the joined operator with its estimates

Proposition 5.3, as a structure `JoinedLinear`. For a large coefficient `P₁` and a small operator
`E` it records bounded maps `solve j` from the sources to the fields of order `j`; the bound (5.12)
with loss `ε ^ (-c)`, for every weight, at `j = 0` and `32 ≤ j ≤ m`; the equation and the
compatibility with `solve 0` for `32 ≤ j ≤ m`; and, for `1 ≤ j ≤ m`, an a priori bound of the slots
of order zero of a field `u` by the slots of order zero of `P u`. That a field is determined by its
slots of order zero also needs injectivity of lowering (`lowerField_injective` in
`NLW.Radial.JoinedLinearDefsInjective`). The structure is not constructed here. The file proves that
lowered sources are dense and that `solve 0` is determined by `solve 32`.
-/

public section

namespace NLW

local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))

/-- Proposition 5.3: the conclusion for fixed parameters, as data: the conclusion for fixed
parameters, as data. It records right inverses of the operator of (5.8) for the orders `32 ≤ j ≤ m`,
in the measure of the center `i₀`, with the loss `ε ^ (-c)` for every weight. No existence is
asserted here; a theorem which produces this structure has to choose `c` before `ε`.

The equation is stated for `32 ≤ j`, where fields have derivatives to spare, and holds among the
slots of order `j - 1`. The estimates hold at order zero and for `32 ≤ j ≤ m`. At order zero the
inverse is a bounded map on sources in `L²` which extends the inverses of higher order by
`solve_lower`. Since `32 ≤ m` and the lowered sources are dense (`denseRange_lowerSource`), it is
the only such extension (`JoinedLinear.solve_zero_unique`). For `0 < j < 32` nothing is claimed about
`solve j`. For `1 ≤ j ≤ m` the field `apriori` bounds the slots of order zero of a field by those of
its image; together with injectivity of lowering this gives uniqueness. The boundary condition at
`x₋` is part of the space of fields. -/
structure JoinedLinear (q : JoinedParams) (P₁ : Smooth) (E : JoinedSmallOperator) (m c : ℕ)
    (i₀ : Option UnitSphere) where
  le_order : 32 ≤ m
  /-- The inverse on the sources of order `j`. -/
  solve : ∀ j : ℕ, q.Source j i₀ →L[ℝ] q.Field j i₀
  solve_le : ∀ j : ℕ, (j = 0 ∨ 32 ≤ j) → j ≤ m → ∀ (i : Option UnitSphere) (h : q.Source j i₀),
    q.fieldNorm i (solve j h : q.FieldSlots j i₀) ≤
      q.ε⁻¹ ^ c * q.sourceNorm i (h : q.SourceSlots j i₀)
  solve_eq : ∀ j : ℕ, 32 ≤ j → j ≤ m → ∀ h : q.Source j i₀,
    q.operator P₁ E j i₀ (solve j h) =
      (q.lowerSource (Nat.sub_le j 1) i₀ h : q.SourceSlots (j - 1) i₀)
  solve_lower : ∀ j : ℕ, 32 ≤ j → j ≤ m → ∀ h : q.Source j i₀,
    q.lowerField (Nat.zero_le j) i₀ (solve j h) = solve 0 (q.lowerSource (Nat.zero_le j) i₀ h)
  apriori : ∀ j : ℕ, 1 ≤ j → j ≤ m → ∀ (u : q.Field j i₀) (i : Option UnitSphere),
    q.fieldNorm i (q.lowerField (Nat.zero_le j) i₀ u : q.FieldSlots 0 i₀) ≤
      q.ε⁻¹ ^ c * q.sourceNorm i
        (q.lowerSourceSlots (Nat.zero_le (j - 1)) i₀ (q.operator P₁ E j i₀ u))

/-- The sources of order `j` are dense among those of a lower order. -/
theorem JoinedParams.denseRange_lowerSource (q : JoinedParams) {j j' : ℕ} (h : j' ≤ j)
    (i₀ : Option UnitSphere) : DenseRange (q.lowerSource h i₀) := by
  refine (denseRange_joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet j' i₀)).mono ?_
  rintro _ ⟨z, rfl⟩
  exact ⟨joinedHigherSourceOf (V := q.sourceSpace) (q.smoothSourceJet j i₀) z,
    Subtype.ext (q.lowerSourceSlots_smoothJet h i₀ z)⟩

/-- The inverse at order zero is determined by the inverse of order `32`. -/
theorem JoinedLinear.solve_zero_unique {q : JoinedParams} {P₁ : Smooth} {E : JoinedSmallOperator}
    {m c : ℕ} {i₀ : Option UnitSphere} (T T' : JoinedLinear q P₁ E m c i₀)
    (h : T.solve 32 = T'.solve 32) : T.solve 0 = T'.solve 0 := by
  refine ContinuousLinearMap.coeFn_injective
    ((q.denseRange_lowerSource (Nat.zero_le 32) i₀).equalizer (T.solve 0).continuous
      (T'.solve 0).continuous (funext fun g => ?_))
  exact (T.solve_lower 32 le_rfl T.le_order g).symm.trans
    ((congrArg (fun S => q.lowerField (Nat.zero_le 32) i₀ (S g)) h).trans
      (T'.solve_lower 32 le_rfl T'.le_order g))

end NLW
