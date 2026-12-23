module

public import NLW.Radial.PrincipalSmallPairing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairings of the regularized small operator

Lemma 5.6 (the averages on the two sides of `E`). The average `Q` acts on weighted fields. An
average over rotations does not commute with the density, so `Q` need not be symmetric; its adjoint
is `Q'`. The derivatives commute with `Q`.

The exterior average is moved onto the test. For a test `S (Y_k F)` this leaves the
pairing of `E` with the test for the averaged field `Q F`, and the operator
`T = Q' S - S Q` on `Y_k F`. The operator `T` allows one derivative, and `T Y_k` is
bounded, so one more integration by parts applies. The coefficients of `E` are
never commuted with the average. Only their derivatives along the fields `Y_i`
enter, and no derivative along the additional flows `Z_j` of the averages.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric operator of size `P` whose commutators with the flows of the
derivatives and with the additional flows `Z` are at most `P |t|`. -/
structure SmallTestOperator (Y : SmallFrame ι H) (Z : κ → AcousticTranslationFlow H)
    (S : H →L[ℝ] H) (P : ℝ) : Prop extends SmallMultiplier Y S P where
  /-- The commutators with the additional flows. -/
  lip_aux : ∀ j, SmallLip (Z j) S P

/-- An average `Q` on weighted fields with adjoint `Q'`, for the test derivatives in
`D`. The constant `M` does not depend on the width. -/
structure SmallRegularizer (Y : SmallFrame ι H) (Z : κ → AcousticTranslationFlow H) (D : Set ι)
    (M : ℝ) (Q Q' : H →L[ℝ] H) : Prop where
  /-- The average is bounded. -/
  norm_le : ‖Q‖ ≤ M
  /-- The adjoint is bounded. -/
  norm_adj_le : ‖Q'‖ ≤ M
  /-- `Q'` is the adjoint of `Q`. -/
  adj : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q' y⟫_ℝ
  /-- The average commutes with the derivatives. -/
  deriv : ∀ i u u', Y.deriv i u u' → Y.deriv i (Q u) (Q u')
  /-- The operator `Q' S - S Q` allows one derivative. -/
  comm : ∀ ⦃S : H →L[ℝ] H⦄ ⦃P : ℝ⦄, SmallTestOperator Y Z S P →
    ∀ i, SmallComm (Y.deriv i) (Q'.comp S - S.comp Q) (M * P)
  /-- The operator `(Q' S - S Q) Y_k` is bounded. -/
  gain : ∀ ⦃S : H →L[ℝ] H⦄ ⦃P : ℝ⦄, SmallTestOperator Y Z S P → ∀ k ∈ D, ∀ ⦃u u' : H⦄,
    Y.deriv k u u' → ‖(Q'.comp S - S.comp Q) u'‖ ≤ M * P * ‖u‖

/-- The identity is an average, of width zero. -/
theorem smallRegularizer_id (Y : SmallFrame ι H) (Z : κ → AcousticTranslationFlow H) (D : Set ι)
    {M : ℝ} (hM : 1 ≤ M) :
    SmallRegularizer Y Z D M (ContinuousLinearMap.id ℝ H) (ContinuousLinearMap.id ℝ H) where
  norm_le := ContinuousLinearMap.norm_id_le.trans hM
  norm_adj_le := ContinuousLinearMap.norm_id_le.trans hM
  adj _ _ := rfl
  deriv _ _ _ h := h
  comm S P hS i u u' _ := by
    have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    refine ⟨0, ?_, ?_⟩
    · have h : (((ContinuousLinearMap.id ℝ H).comp S - S.comp (ContinuousLinearMap.id ℝ H)) u) =
          (0 : H) := sub_self _
      rw [h]
      change HasDerivAt (fun t => ((Y.flow i).act t) 0) (0 + Y.weight i 0) 0
      simp only [map_zero, add_zero]
      exact hasDerivAt_const _ _
    · have h : (((ContinuousLinearMap.id ℝ H).comp S - S.comp (ContinuousLinearMap.id ℝ H)) u') =
          (0 : H) := sub_self _
      rw [h, sub_zero, norm_zero]
      positivity
  gain S P hS k _ u u' _ := by
    have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    have h : (((ContinuousLinearMap.id ℝ H).comp S - S.comp (ContinuousLinearMap.id ℝ H)) u') =
        (0 : H) := sub_self _
    rw [h, norm_zero]
    positivity

variable [Fintype ι]

/-- The pairing of `E` with a test `T z` where the operator `T` allows one
derivative and is bounded on the derivatives `z' i` of `z`. -/
theorem abs_inner_smallOperator_remainder_le {R : ι → H → H → Prop} {κ₀ δ t N : ℝ}
    {e : ι → ι → H →L[ℝ] H} {b : ι → H →L[ℝ] H} {c T : H →L[ℝ] H}
    (hR : ∀ i, SmallSkew (R i) κ₀) (hκ : 0 ≤ κ₀) (he : SmallArray R e b c δ) (hT : ‖T‖ ≤ t)
    (hTc : ∀ i, SmallComm (R i) T t) {F z : H} {u z' : ι → H} {w : ι → ι → H}
    (hw : ∀ i j, R i (u j) (w i j)) (hz : ∀ i, R i z (z' i)) (hF : ‖F‖ ≤ N) (hu : ∀ i, ‖u i‖ ≤ N)
    (hzN : ‖z‖ ≤ N) (hz' : ∀ i, ‖T (z' i)‖ ≤ t * N) :
    |⟪smallOperator e b c F u w, T z⟫_ℝ| ≤
      ((Fintype.card ι : ℝ) ^ 2 * (3 + κ₀) + Fintype.card ι + 1) * (δ * t * N ^ 2) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans he.norm_zeroth
  have ht : 0 ≤ t := (norm_nonneg _).trans hT
  have hij (i j : ι) : |⟪e i j (w i j), T z⟫_ℝ| ≤ (3 + κ₀) * (δ * t * N ^ 2) := by
    have h₁ := abs_inner_small_parts_le (hR i) hκ (he.norm_principal i j) (he.comm i i j) hδ
      hT (hTc i) ht (hw i j) (hz i) (hu j) hzN
    have h₂ : |⟪e i j (u j), T (z' i)⟫_ℝ| ≤ (δ * N) * (t * N) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul
        (((e i j).le_of_opNorm_le (he.norm_principal i j) _).trans
          (mul_le_mul_of_nonneg_left (hu j) hδ)) (hz' i) (norm_nonneg _)
            (mul_nonneg hδ ((norm_nonneg _).trans (hu j))))
    calc
      _ = |(⟪e i j (w i j), T z⟫_ℝ + ⟪e i j (u j), T (z' i)⟫_ℝ) - ⟪e i j (u j), T (z' i)⟫_ℝ| := by
        rw [add_sub_cancel_right]
      _ ≤ _ := abs_sub _ _
      _ ≤ (δ * t + δ * t + κ₀ * (δ * t)) * N ^ 2 + (δ * N) * (t * N) := add_le_add h₁ h₂
      _ = _ := by ring
  rw [inner_smallOperator]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ((3 + κ₀) * (δ * t * N ^ 2)) +
        (Fintype.card ι + 1) * (δ * t * N ^ 2) :=
      add_le_add (abs_smallOperator_sum_le hij) (abs_inner_smallOperator_lower_le he hF hu
        ((T.le_of_opNorm_le hT z).trans (mul_le_mul_of_nonneg_left hzN ht)))
    _ = _ := by ring

/-- The constant of the regularized pairing for `n` derivatives, a density with
logarithmic derivatives at most `Λ`, commutators of the fields of size `γ`, an
average with constant `M` and a test operator with constant `G`. -/
@[expose] def smallRegularConstant (n : ℕ) (Λ γ M G : ℝ) : ℝ :=
  ((n : ℝ) ^ 2 * (4 + 4 * Λ + γ) + n + 1) * (1 + 2 * Λ + G + 2 * M * (1 + γ)) * M ^ 2

theorem smallRegularConstant_nonneg (n : ℕ) {Λ γ M G : ℝ} (hΛ : 0 ≤ Λ) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hG : 0 ≤ G) : 0 ≤ smallRegularConstant n Λ γ M G := by
  unfold smallRegularConstant
  positivity

variable {Y : SmallFrame ι H} {Z : κ → AcousticTranslationFlow H} {D : Set ι} {M : ℝ}
  {Q Q' : H →L[ℝ] H} {e : ι → ι → H →L[ℝ] H} {b : ι → H →L[ℝ] H} {c S : H →L[ℝ] H} {δ P Λ : ℝ}

omit [Fintype ι] in
private theorem regular_skew (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (i : ι) :
    SmallSkew (Y.deriv i) (2 * Λ) := fun _ _ _ _ hu hv =>
  (smallSkew_flowDeriv (Y.flow i) (Y.weight i) hu hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΛ i) two_pos.le) (by positivity))

omit [Fintype ι] in
private theorem norm_remainder_le (hQ : SmallRegularizer Y Z D M Q Q') (hM : 0 ≤ M)
    (hS : ‖S‖ ≤ P) : ‖Q'.comp S - S.comp Q‖ ≤ 2 * M * P := by
  have hP : 0 ≤ P := (norm_nonneg _).trans hS
  have h₁ := (Q'.opNorm_comp_le S).trans (mul_le_mul hQ.norm_adj_le hS (norm_nonneg _) hM)
  have h₂ := (S.opNorm_comp_le Q).trans (mul_le_mul hS hQ.norm_le (norm_nonneg _) hP)
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

private theorem regular_split (hQ : SmallRegularizer Y Z D M Q Q') (F z : H) (u : ι → H)
    (w : ι → ι → H) : ⟪Q (smallOperator e b c F u w), S z⟫_ℝ =
      ⟪smallOperator e b c F u w, S (Q z)⟫_ℝ +
        ⟪smallOperator e b c F u w, (Q'.comp S - S.comp Q) z⟫_ℝ := by
  rw [hQ.adj, ← inner_add_right]
  congr 1
  change Q' (S z) = S (Q z) + (Q' (S z) - S (Q z))
  rw [add_sub_cancel]

private theorem regular_constant {n : ℕ} {γ G N : ℝ} (hΛ : 0 ≤ Λ) (hγ : 0 ≤ γ) (hM : 0 ≤ M)
    (hδ : 0 ≤ δ) (hP : 0 ≤ P) :
    ((n : ℝ) ^ 2 * (4 + 2 * (2 * Λ) + γ) + n + 1) *
        (δ * ((1 + 2 * Λ + G) * P) * (M * N) ^ 2) +
      ((n : ℝ) ^ 2 * (3 + 2 * Λ) + n + 1) * (δ * (2 * M * (1 + γ) * P) * (M * N) ^ 2) ≤
        smallRegularConstant n Λ γ M G * (δ * P * N ^ 2) := by
  have h₀ : 3 + 2 * Λ ≤ 4 + 4 * Λ + γ := by linarith
  have h₁ : (n : ℝ) ^ 2 * (3 + 2 * Λ) + n + 1 ≤ (n : ℝ) ^ 2 * (4 + 4 * Λ + γ) + n + 1 := by
    linarith only [mul_le_mul_of_nonneg_left h₀ (sq_nonneg (n : ℝ))]
  have h₂ : 0 ≤ δ * (2 * M * (1 + γ) * P) * (M * N) ^ 2 := by positivity
  refine (add_le_add_right (mul_le_mul_of_nonneg_right h₁ h₂) _).trans_eq ?_
  unfold smallRegularConstant
  ring

variable [CompleteSpace H]

/-- Lemma 5.6, (5.38), for the regularized operator `Q E Q` and a test `S (Y_k F)` with one
derivative. The coefficients of `E` need one derivative along the fields `Y_i` only. The hypothesis
`hgain` bounds `[S, e i j] Y_k`; this commutator is zero when `S` and the principal coefficients `e
i j` are scalar multiplication operators. No size of the second derivatives `w` enters, and the
constant does not depend on the width of `Q`. -/
theorem abs_inner_regularized_first_le (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ)
    (hQ : SmallRegularizer Y Z D M Q Q') (hM : 1 ≤ M) (he : SmallCoefficients Y e b c δ)
    (hS : SmallTestOperator Y Z S P) {k : ι} (hk : k ∈ D) {G : ℝ} (hG : 0 ≤ G)
    (hgain : ∀ i j, SmallGain (Y.deriv k) S (e i j) (G * (P * δ)))
    {F : H} {u : ι → H} {w : ι → ι → H} (hj : SmallJet Y.deriv F u w) {N γ : ℝ} (hγ : 0 ≤ γ)
    (hw : ∀ i, ‖w i k - w k i‖ ≤ γ * N) (hF : ‖F‖ ≤ N) (hu : ∀ i, ‖u i‖ ≤ N) :
    |⟪Q (smallOperator e b c (Q F) (fun i => Q (u i)) fun i j => Q (w i j)), S (u k)⟫_ℝ| ≤
      smallRegularConstant (Fintype.card ι) Λ γ M G * (δ * P * N ^ 2) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans he.norm_zeroth
  have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hN : 0 ≤ N := (norm_nonneg _).trans hF
  have hNM : N ≤ M * N := le_mul_of_one_le_left hN hM
  have hQn {x : H} {a : ℝ} (hx : ‖x‖ ≤ a) : ‖Q x‖ ≤ M * a :=
    (Q.le_of_opNorm_le hQ.norm_le x).trans (mul_le_mul_of_nonneg_left hx hM₀)
  have hjQ : SmallJet Y.deriv (Q F) (fun i => Q (u i)) fun i j => Q (w i j) :=
    ⟨fun i => hQ.deriv i _ _ (hj.first i), fun i j => hQ.deriv i _ _ (hj.second i j)⟩
  have hP₁ : P + 2 * Λ * P ≤ (1 + 2 * Λ + G) * P := by linarith only [mul_nonneg hG hP]
  have hP₂ : P ≤ (1 + 2 * Λ + G) * P := by
    linarith only [mul_nonneg hG hP, mul_nonneg hΛ₀ hP]
  have h₁ := abs_inner_smallOperator_first_le (regular_skew hΛ) (by positivity) he.smallArray
    (hS.toSmallMultiplier.smallTest hΛ hP₁ hP₂) hjQ (k := k) (g := γ) (N := M * N)
    (fun i j => (hgain i j).mono (by
      linarith only [mul_nonneg (mul_nonneg hΛ₀ hP) hδ, mul_nonneg hP hδ]))
    (fun i => by
      rw [← map_sub]
      exact (hQn (hw i)).trans_eq (by ring)) (hQn hF) fun i => hQn (hu i)
  let T := Q'.comp S - S.comp Q
  have hT : ‖T‖ ≤ 2 * M * P := norm_remainder_le hQ hM₀ hS.norm_le
  have hle {a : ℝ} (ha : a ≤ 2 * M * P) : a ≤ 2 * M * (1 + γ) * P := by
    linarith only [ha, mul_nonneg (mul_nonneg hM₀ hP) hγ]
  have h₂ := abs_inner_smallOperator_remainder_le (T := T) (t := 2 * M * (1 + γ) * P)
    (N := M * N) (regular_skew hΛ) (by positivity) he.smallArray (hle hT)
    (fun i u u' h => by
      obtain ⟨v, hv, hvn⟩ := hQ.comm hS i h
      exact ⟨v, hv, hvn.trans (mul_le_mul_of_nonneg_right
        (hle (by linarith only [mul_nonneg hM₀ hP])) (norm_nonneg _))⟩)
    hjQ.second (fun i => hj.second i k) (hQn hF) (fun i => hQn (hu i)) ((hu k).trans hNM)
    (fun i => by
      have h₃ := (hQ.gain hS k hk (hj.second k i)).trans
        (mul_le_mul_of_nonneg_left (hu i) (by positivity))
      have h₄ := (T.le_of_opNorm_le hT (w i k - w k i)).trans
        (mul_le_mul_of_nonneg_left (hw i) (by positivity))
      have h₅ : T (w i k) = T (w k i) + T (w i k - w k i) := by rw [map_sub, add_sub_cancel]
      rw [h₅]
      refine (norm_add_le _ _).trans ((add_le_add h₃ h₄).trans ?_)
      have h₆ : 2 * M * (1 + γ) * P * N ≤ 2 * M * (1 + γ) * P * (M * N) :=
        mul_le_mul_of_nonneg_left hNM (by positivity)
      linarith only [h₆, mul_nonneg (mul_nonneg hM₀ hP) hN])
  rw [regular_split hQ]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans
    (regular_constant hΛ₀ hγ hM₀ hδ hP))

/-- Lemma 5.6, (5.38), for the regularized operator `Q E Q` and a test `S F` without a derivative.
-/
theorem abs_inner_regularized_zeroth_le (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ)
    (hQ : SmallRegularizer Y Z D M Q Q') (hM : 1 ≤ M) (he : SmallCoefficients Y e b c δ)
    (hS : SmallTestOperator Y Z S P) {F : H} {u : ι → H} {w : ι → ι → H}
    (hj : SmallJet Y.deriv F u w) {N γ G : ℝ} (hγ : 0 ≤ γ) (hG : 0 ≤ G) (hF : ‖F‖ ≤ N)
    (hu : ∀ i, ‖u i‖ ≤ N) :
    |⟪Q (smallOperator e b c (Q F) (fun i => Q (u i)) fun i j => Q (w i j)), S F⟫_ℝ| ≤
      smallRegularConstant (Fintype.card ι) Λ γ M G * (δ * P * N ^ 2) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans he.norm_zeroth
  have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hN : 0 ≤ N := (norm_nonneg _).trans hF
  have hNM : N ≤ M * N := le_mul_of_one_le_left hN hM
  have hQn {x : H} {a : ℝ} (hx : ‖x‖ ≤ a) : ‖Q x‖ ≤ M * a :=
    (Q.le_of_opNorm_le hQ.norm_le x).trans (mul_le_mul_of_nonneg_left hx hM₀)
  have hjQ : SmallJet Y.deriv (Q F) (fun i => Q (u i)) fun i j => Q (w i j) :=
    ⟨fun i => hQ.deriv i _ _ (hj.first i), fun i j => hQ.deriv i _ _ (hj.second i j)⟩
  have hP₁ : P + 2 * Λ * P ≤ (1 + 2 * Λ + G) * P := by linarith only [mul_nonneg hG hP]
  have hP₂ : P ≤ (1 + 2 * Λ + G) * P := by
    linarith only [mul_nonneg hG hP, mul_nonneg hΛ₀ hP]
  have h₁ := abs_inner_smallOperator_zeroth_le (regular_skew hΛ) (by positivity) he.smallArray
    (hS.toSmallMultiplier.smallTest hΛ hP₁ hP₂) hjQ (N := M * N) (hQn hF) fun i => hQn (hu i)
  let T := Q'.comp S - S.comp Q
  have hT : ‖T‖ ≤ 2 * M * P := norm_remainder_le hQ hM₀ hS.norm_le
  have hle {a : ℝ} (ha : a ≤ 2 * M * P) : a ≤ 2 * M * (1 + γ) * P := by
    linarith only [ha, mul_nonneg (mul_nonneg hM₀ hP) hγ]
  have h₂ := abs_inner_smallOperator_remainder_le (T := T) (t := 2 * M * (1 + γ) * P)
    (N := M * N) (regular_skew hΛ) (by positivity) he.smallArray (hle hT)
    (fun i u u' h => by
      obtain ⟨v, hv, hvn⟩ := hQ.comm hS i h
      exact ⟨v, hv, hvn.trans (mul_le_mul_of_nonneg_right
        (hle (by linarith only [mul_nonneg hM₀ hP])) (norm_nonneg _))⟩)
    hjQ.second hj.first (hQn hF) (fun i => hQn (hu i)) (hF.trans hNM)
    (fun i => (T.le_of_opNorm_le (hle hT) (u i)).trans
      (mul_le_mul_of_nonneg_left ((hu i).trans hNM) (by positivity)))
  rw [regular_split hQ]
  refine (abs_add_le _ _).trans ((add_le_add (h₁.trans (mul_le_mul_of_nonneg_right ?_ ?_))
    h₂).trans (regular_constant hΛ₀ hγ hM₀ hδ hP))
  · have h₃ : 3 + 2 * Λ ≤ 4 + 2 * (2 * Λ) + γ := by linarith
    linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (Fintype.card ι : ℝ))]
  · positivity

end NLW
