module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Bounded extensions of two prescribed operator actions

A rank-one interpolation followed by a rank-one correction realizes compatible
operator and adjoint values. Orthogonalizing the inputs gives a bounded
skew-adjoint extension of two prescribed skew-symmetric actions.
-/

public section

namespace NLW

open InnerProductSpace
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

private noncomputable def interpolate (a b : E) : E →L[ℂ] E :=
  rankOne ℂ (⟪a, a⟫⁻¹ • b) a

omit [CompleteSpace E] in
private theorem interpolate_apply_self {a b : E} (h : a = 0 → b = 0) :
    interpolate a b a = b := by
  by_cases ha : a = 0
  · simp [ha, h ha]
  · rw [interpolate, rankOne_apply, smul_smul,
      mul_inv_cancel₀ ((inner_self_ne_zero (𝕜 := ℂ)).2 ha), one_smul]

omit [CompleteSpace E] in
private theorem interpolate_apply_eq_zero {a b z : E} (h : ⟪a, z⟫ = 0) :
    interpolate a b z = 0 := by
  simp only [interpolate, rankOne_apply, h, zero_smul]

private theorem interpolate_adjoint_apply_eq_zero {a b z : E} (h : ⟪b, z⟫ = 0) :
    (interpolate a b).adjoint z = 0 := by
  simp only [interpolate, adjoint_rankOne, rankOne_apply, inner_smul_left, h, mul_zero,
    zero_smul]

private noncomputable def pairExtension (y v u w : E) : E →L[ℂ] E :=
  let B := interpolate y v
  B + (interpolate u (w - B.adjoint u)).adjoint

private theorem pairExtension_spec {y v u w : E} (h : ⟪u, v⟫ = ⟪w, y⟫)
    (hy : y = 0 → v = 0) (hu : u = 0 → w = 0) :
    pairExtension y v u w y = v ∧ (pairExtension y v u w).adjoint u = w := by
  let B := interpolate y v
  have hB : B y = v := interpolate_apply_self hy
  have horth : ⟪w - B.adjoint u, y⟫ = 0 := by
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hB, h, sub_self]
  have hzero (hu₀ : u = 0) : w - B.adjoint u = 0 := by
    rw [hu hu₀, hu₀, map_zero, sub_zero]
  constructor
  · change B y + (interpolate u (w - B.adjoint u)).adjoint y = v
    rw [hB, interpolate_adjoint_apply_eq_zero horth, add_zero]
  · unfold pairExtension
    rw [map_add, ContinuousLinearMap.adjoint_adjoint]
    change B.adjoint u + interpolate u (w - B.adjoint u) u = w
    rw [interpolate_apply_self hzero, add_sub_cancel]

/-- Compatible values on one vector and on one adjoint test vector are realized by a bounded
operator. The displayed decomposition makes its range lie in the span of two vectors. -/
theorem exists_rankOne_add_rankOne_apply_adjoint_apply {y v u w : E}
    (h : ⟪u, v⟫ = ⟪w, y⟫) (hy : y = 0 → v = 0) (hu : u = 0 → w = 0) :
    ∃ L : E →L[ℂ] E, L y = v ∧ L.adjoint u = w ∧
      ∃ p q : E, L = rankOne ℂ p y + rankOne ℂ u q := by
  obtain ⟨hLy, hLu⟩ := pairExtension_spec h hy hu
  refine ⟨pairExtension y v u w, hLy, hLu, ⟪y, y⟫⁻¹ • v,
    ⟪u, u⟫⁻¹ • (w - (interpolate y v).adjoint u), ?_⟩
  simp only [pairExtension, interpolate, adjoint_rankOne]

private theorem exists_skew_adjoint_apply {a b : E} (h : ⟪a, b⟫ = -⟪b, a⟫)
    (hzero : a = 0 → b = 0) :
    ∃ S : E →L[ℂ] E, S.adjoint = -S ∧ S a = b ∧
      ∀ z : E, ⟪a, z⟫ = 0 → ⟪b, z⟫ = 0 → S z = 0 := by
  let B := interpolate a b
  let C := interpolate a (-b - B.adjoint a)
  let T := pairExtension a b a (-b)
  let S := (2 : ℂ)⁻¹ • (T - T.adjoint)
  have hpair : ⟪a, b⟫ = ⟪-b, a⟫ := by rw [inner_neg_left, h]
  obtain ⟨hTa, hTadj⟩ := pairExtension_spec hpair hzero
    (fun ha ↦ by rw [hzero ha, neg_zero])
  have hstar : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  refine ⟨S, ?_, ?_, ?_⟩
  · change ((2 : ℂ)⁻¹ • (T - T.adjoint)).adjoint = -((2 : ℂ)⁻¹ • (T - T.adjoint))
    rw [map_smulₛₗ, hstar, map_sub, ContinuousLinearMap.adjoint_adjoint, ← smul_neg, neg_sub]
  · change (2 : ℂ)⁻¹ • (T a - T.adjoint a) = b
    rw [hTa, hTadj, sub_neg_eq_add, ← two_smul ℂ b, smul_smul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  · intro z haz hbz
    have hBz : B z = 0 := interpolate_apply_eq_zero haz
    have hBz' : B.adjoint z = 0 := interpolate_adjoint_apply_eq_zero hbz
    have hres : ⟪-b - B.adjoint a, z⟫ = 0 := by
      rw [inner_sub_left, inner_neg_left, hbz, neg_zero, ContinuousLinearMap.adjoint_inner_left,
        hBz, inner_zero_right, sub_zero]
    have hCz : C z = 0 := interpolate_apply_eq_zero haz
    have hCz' : C.adjoint z = 0 := interpolate_adjoint_apply_eq_zero hres
    have hTz : T z = 0 := by
      change B z + C.adjoint z = 0
      rw [hBz, hCz', add_zero]
    have hTz' : T.adjoint z = 0 := by
      change (B + C.adjoint).adjoint z = 0
      rw [map_add, ContinuousLinearMap.adjoint_adjoint]
      change B.adjoint z + C z = 0
      rw [hBz', hCz, add_zero]
    change (2 : ℂ)⁻¹ • (T z - T.adjoint z) = 0
    rw [hTz, hTz', sub_zero, smul_zero]

/-- Two prescribed skew-symmetric actions have a bounded skew-adjoint extension.
The zero and collinearity conditions hold for values of a linear map on its domain. -/
theorem exists_skew_adjoint_apply_pair {y v u w : E}
    (hyy : ⟪y, v⟫ = -⟪v, y⟫) (hyu : ⟪y, w⟫ = -⟪v, u⟫)
    (huy : ⟪u, v⟫ = -⟪w, y⟫) (huu : ⟪u, w⟫ = -⟪w, u⟫)
    (hy : y = 0 → v = 0) (hlinear : ∀ c : ℂ, u = c • y → w = c • v) :
    ∃ L : E →L[ℂ] E, L.adjoint = -L ∧ L y = v ∧ L u = w := by
  obtain ⟨S, hS, hSy, _⟩ := exists_skew_adjoint_apply hyy hy
  let c := ⟪y, y⟫⁻¹ * ⟪y, u⟫
  let a := u - c • y
  let b := w - S u
  have ha : a = u - c • y := rfl
  have hb : ⟪y, b⟫ = 0 := by
    change ⟪y, w - S u⟫ = 0
    rw [inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left, hS]
    change ⟪y, w⟫ - ⟪-(S y), u⟫ = 0
    rw [hSy, inner_neg_left, hyu, sub_self]
  have hab₀ : a = 0 → b = 0 := by
    intro ha₀
    have hu : u = c • y := sub_eq_zero.mp ha₀
    change w - S u = 0
    rw [hlinear c hu, hu, map_smul, hSy, sub_self]
  have hya : ⟪y, a⟫ = 0 := by
    rw [ha, inner_sub_right, inner_smul_right]
    by_cases hy₀ : y = 0
    · simp [hy₀]
    · have hne : ⟪y, y⟫ ≠ 0 := (inner_self_ne_zero (𝕜 := ℂ)).2 hy₀
      change ⟪y, u⟫ - (⟪y, y⟫⁻¹ * ⟪y, u⟫) * ⟪y, y⟫ = 0
      rw [mul_right_comm, inv_mul_cancel₀ hne, one_mul, sub_self]
  have hay : ⟪a, y⟫ = 0 := by rw [← inner_conj_symm, hya, map_zero]
  have hby : ⟪b, y⟫ = 0 := by
    change ⟪w - S u, y⟫ = 0
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_right, hS]
    change ⟪w, y⟫ - ⟪u, -(S y)⟫ = 0
    rw [hSy, inner_neg_right, huy, neg_neg, sub_self]
  have hab : ⟪a, b⟫ = -⟪b, a⟫ := by
    have hab_left : ⟪a, b⟫ = ⟪u, b⟫ := by
      rw [ha, inner_sub_left, inner_smul_left, hb, mul_zero, sub_zero]
    have hab_right : ⟪b, a⟫ = ⟪b, u⟫ := by
      rw [ha, inner_sub_right, inner_smul_right, hby, mul_zero, sub_zero]
    rw [hab_left, hab_right]
    change ⟪u, w - S u⟫ = -⟪w - S u, u⟫
    have hSu : ⟪S u, u⟫ = -⟪u, S u⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hS]
      exact inner_neg_right _ _
    rw [inner_sub_left, inner_sub_right, huu, hSu, sub_neg_eq_add, neg_add, sub_eq_add_neg]
  obtain ⟨R, hR, hRa, hkill⟩ := exists_skew_adjoint_apply hab hab₀
  have hRy := hkill y hay hby
  have hRu : R u = b := by
    rw [ha, map_sub, map_smul, hRy, smul_zero, sub_zero] at hRa
    exact hRa
  refine ⟨S + R, ?_, ?_, ?_⟩
  · rw [map_add, hS, hR, neg_add]
  · change S y + R y = v
    rw [hSy, hRy, add_zero]
  · change S u + R u = w
    rw [hRu]
    exact add_sub_cancel (S u) w

/-- Two actions of a linear operator on a submodule have a bounded skew-adjoint extension
when the four inner-product identities hold on the chosen pair. -/
theorem exists_skew_adjoint_apply_pair_of_linearMap {D : Submodule ℂ E}
    (A : D →ₗ[ℂ] E) (y u : D)
    (hyy : ⟪(y : E), A y⟫ = -⟪A y, (y : E)⟫)
    (hyu : ⟪(y : E), A u⟫ = -⟪A y, (u : E)⟫)
    (huy : ⟪(u : E), A y⟫ = -⟪A u, (y : E)⟫)
    (huu : ⟪(u : E), A u⟫ = -⟪A u, (u : E)⟫) :
    ∃ L : E →L[ℂ] E, L.adjoint = -L ∧ L y = A y ∧ L u = A u := by
  refine exists_skew_adjoint_apply_pair hyy hyu huy huu ?_ ?_
  · intro hy
    have hy₀ : y = 0 := Subtype.ext hy
    rw [hy₀, map_zero]
  · intro c hu
    have hu' : u = c • y := Subtype.ext hu
    calc
      A u = A (c • y) := congrArg A hu'
      _ = c • A y := map_smul A c y

end NLW
