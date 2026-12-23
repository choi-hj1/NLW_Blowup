module

public import NLW.Radial.PrincipalSmallCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged large term against the outer multiplier

Section 5.4, (5.37) and (5.39). On a real inner product space with two derivatives `X = ∂ₓ` and `T =
∂_Ω`, given as relations, let `Q` be a symmetric contraction which commutes with them, and let `P`
be a symmetric coefficient with `[X, P] = P'` and `[T, P] = P°`. The large term is `L = X Q P Q u +
j Q P' Q u`.

* Against `u` it is exactly `(j + 1/2) ⟨P' Q u, Q u⟩`.
* Against `η T F`, where `η` is a coefficient with small derivative along `X`, it is bounded
  without a derivative of `u`.
* Against `F` it is bounded by `p ‖u‖² + j p ‖u‖ ‖F‖`, where `p` bounds both `P` and `P'`.
* Replacing `Q` by a nearby average `A` such that `A - Q` and `(A - Q) X` are small changes the
  large term by a small bounded operator. This is the conjugation of the averages by the weight.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A symmetric coefficient `P` on a space with a derivative `R`, with derivative `P'`: if `u` has
the derivative `u'` then `P u` has the derivative `P u' + P' u`. -/
structure JoinedBasicCoefficient (R : H → H → Prop) (P P' : H →L[ℝ] H) (p p' : ℝ) : Prop where
  norm_le : ‖P‖ ≤ p
  norm_deriv_le : ‖P'‖ ≤ p'
  symm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ
  leibniz : ∀ ⦃u u' : H⦄, R u u' → R (P u) (P u' + P' u)

/-- A symmetric contraction which commutes with a derivative. -/
structure JoinedBasicAverage (R : H → H → Prop) (Q : H →L[ℝ] H) : Prop where
  norm_le : ‖Q‖ ≤ 1
  symm : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ
  deriv : ∀ ⦃u u' : H⦄, R u u' → R (Q u) (Q u')

/-- The large term `X Q P Q u + j Q P' Q u` for a field `u` with derivative `u'`. -/
@[expose] noncomputable def joinedBasicLarge (Q P P' : H →L[ℝ] H) (j : ℝ) (u u' : H) : H :=
  Q (P (Q u') + P' (Q u)) + j • Q (P' (Q u))

private theorem skew_eq {R : H → H → Prop} (hR : SmallSkew R 0) {u u' v v' : H} (hu : R u u')
    (hv : R v v') : ⟪u', v⟫_ℝ + ⟪u, v'⟫_ℝ = 0 :=
  abs_nonpos_iff.1 ((hR hu hv).trans_eq (zero_mul _))

private theorem abs_inner_apply_le {A : H →L[ℝ] H} {a : ℝ} (hA : ‖A‖ ≤ a) (u v : H) :
    |⟪A u, v⟫_ℝ| ≤ a * (‖u‖ * ‖v‖) :=
  (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (A.le_of_opNorm_le hA u)
    (norm_nonneg v)).trans_eq (mul_assoc _ _ _))

theorem JoinedBasicAverage.norm_apply_le {R : H → H → Prop} {Q : H →L[ℝ] H}
    (hQ : JoinedBasicAverage R Q) (u : H) : ‖Q u‖ ≤ ‖u‖ :=
  (Q.le_of_opNorm_le hQ.norm_le u).trans_eq (one_mul _)

variable {X T : H → H → Prop} {Q P P' P₀ : H →L[ℝ] H} {p : ℝ}

/-- Proposition 5.7, step 2 of the proof: the large term against `u`. -/
theorem inner_joinedBasicLarge_self (hX : SmallSkew X 0) (hQ : JoinedBasicAverage X Q)
    (hP : JoinedBasicCoefficient X P P' p p) (j : ℝ) {u u' : H} (hu : X u u') :
    ⟪joinedBasicLarge Q P P' j u u', u⟫_ℝ = (j + 1 / 2) * ⟪P' (Q u), Q u⟫_ℝ := by
  have h := skew_eq hX (hP.leibniz (hQ.deriv hu)) (hQ.deriv hu)
  have h₁ : ⟪P (Q u), Q u'⟫_ℝ = ⟪P (Q u'), Q u⟫_ℝ := by
    rw [hP.symm, real_inner_comm]
  rw [inner_add_left, h₁] at h
  rw [joinedBasicLarge, inner_add_left, real_inner_smul_left, hQ.symm, hQ.symm, inner_add_left]
  linarith only [h]

/-- Proposition 5.7, step 2 of the proof: the large term against `η T F`. The vector `w` stands for
`T F` with `X w = w'`, and `P Q w' = P (T Q u)` expresses `X T F = T u` on the support of the
coefficient. The number `e` bounds `η`, and `e'` bounds the derivative of `η` along `X` and the
commutator of `η` with the average after one derivative. -/
theorem abs_inner_joinedBasicLarge_time_le (hX : SmallSkew X 0) (hT : SmallSkew T 0)
    (hQ : JoinedBasicAverage X Q) (hP : JoinedBasicCoefficient X P P' p p)
    (hP₀ : JoinedBasicCoefficient T P P₀ p p) {η η' : H →L[ℝ] H} {e e' : ℝ}
    (hη : JoinedBasicCoefficient X η η' e e') (hηT : ∀ ⦃u u' : H⦄, T u u' → T (η u) (η u'))
    (hηP : ∀ x, η (P x) = P (η x)) (hgain : SmallGain X η Q e') {j : ℝ} (hj : 0 ≤ j)
    {u u' w w' t : H} (hu : X u u') (ht : T (Q u) t) (hw : X w w') (hw' : P (Q w') = P t) :
    |⟪joinedBasicLarge Q P P' j u u', η w⟫_ℝ| ≤
      p * e * ‖u‖ ^ 2 + (2 * e' + j * e) * (p * (‖u‖ * ‖w‖)) := by
  have hp : 0 ≤ p := (norm_nonneg _).trans hP.norm_le
  have he : 0 ≤ e := (norm_nonneg _).trans hη.norm_le
  have he' : 0 ≤ e' := (norm_nonneg _).trans hη.norm_deriv_le
  have hQu := hQ.norm_apply_le u
  have hQw := hQ.norm_apply_le w
  let g := P (Q u)
  let g' := P (Q u') + P' (Q u)
  have hg : X g g' := hP.leibniz (hQ.deriv hu)
  have hgn : ‖g‖ ≤ p * ‖u‖ := (P.le_of_opNorm_le hP.norm_le _).trans
    (mul_le_mul_of_nonneg_left hQu hp)
  -- the commutator of the coefficient with the average
  have h₁ : |⟪η (Q g') - Q (η g'), w⟫_ℝ| ≤ e' * (p * (‖u‖ * ‖w‖)) := by
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right ((hgain hg).trans
      (mul_le_mul_of_nonneg_left hgn he')) (norm_nonneg w)).trans_eq (by ring))
  -- the derivative of the coefficient
  have h₂ : |⟪η' g, Q w⟫_ℝ| ≤ e' * (p * (‖u‖ * ‖w‖)) := by
    refine (abs_inner_apply_le hη.norm_deriv_le _ _).trans (mul_le_mul_of_nonneg_left ?_ he')
    exact (mul_le_mul hgn hQw (norm_nonneg _) (by positivity)).trans_eq (by ring)
  -- the integration by parts along `T`
  have h₃ : |⟪η g, Q w'⟫_ℝ| ≤ p * e * ‖u‖ ^ 2 := by
    have h₄ : ⟪η g, Q w'⟫_ℝ = ⟪η (P (Q u)), t⟫_ℝ := by
      change ⟪η (P (Q u)), Q w'⟫_ℝ = _
      rw [hηP, hP.symm, hw', ← hP.symm]
    have h₅ := skew_eq hT (hηT (hP₀.leibniz ht)) ht
    have h₆ : ⟪η (P t), Q u⟫_ℝ = ⟪η (P (Q u)), t⟫_ℝ := by
      rw [hη.symm, hP.symm, ← hηP, real_inner_comm]
    rw [map_add, inner_add_left, h₆] at h₅
    have h₇ : |⟪η (P₀ (Q u)), Q u⟫_ℝ| ≤ p * e * ‖u‖ ^ 2 := by
      refine (abs_inner_apply_le hη.norm_le _ _).trans ?_
      have h₈ := (P₀.le_of_opNorm_le hP₀.norm_deriv_le (Q u)).trans
        (mul_le_mul_of_nonneg_left hQu hp)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul h₈ hQu (norm_nonneg _) (by positivity))
        he).trans_eq (by ring)
    have h₉ : ⟪η (P (Q u)), t⟫_ℝ = -(⟪η (P₀ (Q u)), Q u⟫_ℝ) / 2 := by linarith only [h₅]
    rw [h₄, h₉, abs_div, abs_neg, abs_two]
    linarith only [h₇, abs_nonneg ⟪η (P₀ (Q u)), Q u⟫_ℝ]
  -- the term with the undifferentiated coefficient
  have h₄ : |j * ⟪Q (P' (Q u)), η w⟫_ℝ| ≤ j * e * (p * (‖u‖ * ‖w‖)) := by
    rw [abs_mul, abs_of_nonneg hj, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hj
    have h₅ : ‖Q (P' (Q u))‖ ≤ p * ‖u‖ := (hQ.norm_apply_le _).trans
      ((P'.le_of_opNorm_le hP.norm_deriv_le _).trans (mul_le_mul_of_nonneg_left hQu hp))
    exact (mul_le_mul h₅ (η.le_of_opNorm_le hη.norm_le w) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h₅ : ⟪Q g', η w⟫_ℝ = ⟪η (Q g') - Q (η g'), w⟫_ℝ - ⟪η' g, Q w⟫_ℝ - ⟪η g, Q w'⟫_ℝ := by
    have h₆ := skew_eq hX (hη.leibniz hg) (hQ.deriv hw)
    rw [inner_add_left] at h₆
    rw [inner_sub_left, hη.symm, hQ.symm (η g')]
    linarith only [h₆]
  have h₆ : ⟪joinedBasicLarge Q P P' j u u', η w⟫_ℝ = ⟪η (Q g') - Q (η g'), w⟫_ℝ -
      ⟪η' g, Q w⟫_ℝ - ⟪η g, Q w'⟫_ℝ + j * ⟪Q (P' (Q u)), η w⟫_ℝ := by
    rw [joinedBasicLarge, inner_add_left, real_inner_smul_left, ← h₅]
  rw [h₆]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq (by ring))

/-- Proposition 5.7, step 2 of the proof: the large term against `F`. The vector `f` stands for `F`
with `X f = f'`, and `P Q f' = P Q u` expresses `X F = u` on the support of the coefficient. The
number `p` bounds both `P` and `P'`; the term with `P'` carries the factor `j`. -/
theorem abs_inner_joinedBasicLarge_field_le (hX : SmallSkew X 0) (hQ : JoinedBasicAverage X Q)
    (hP : JoinedBasicCoefficient X P P' p p) {j : ℝ} (hj : 0 ≤ j) {u u' f f' : H} (hu : X u u')
    (hf : X f f') (hf' : P (Q f') = P (Q u)) :
    |⟪joinedBasicLarge Q P P' j u u', f⟫_ℝ| ≤ p * ‖u‖ ^ 2 + j * (p * (‖u‖ * ‖f‖)) := by
  have hp : 0 ≤ p := (norm_nonneg _).trans hP.norm_le
  have hQu := hQ.norm_apply_le u
  have h := skew_eq hX (hP.leibniz (hQ.deriv hu)) (hQ.deriv hf)
  have h₁ : ⟪P (Q u), Q f'⟫_ℝ = ⟪P (Q u), Q u⟫_ℝ := by rw [hP.symm, hf', ← hP.symm]
  have h₂ : ⟪joinedBasicLarge Q P P' j u u', f⟫_ℝ =
      -⟪P (Q u), Q u⟫_ℝ + j * ⟪Q (P' (Q u)), f⟫_ℝ := by
    rw [joinedBasicLarge, inner_add_left, real_inner_smul_left, hQ.symm]
    linarith only [h, h₁]
  have h₃ : |⟪P (Q u), Q u⟫_ℝ| ≤ p * ‖u‖ ^ 2 := by
    refine (abs_inner_apply_le hP.norm_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hp)
    exact (mul_le_mul hQu hQu (norm_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm
  have h₄ : |j * ⟪Q (P' (Q u)), f⟫_ℝ| ≤ j * (p * (‖u‖ * ‖f‖)) := by
    rw [abs_mul, abs_of_nonneg hj]
    refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) hj
    have h₅ : ‖Q (P' (Q u))‖ ≤ p * ‖u‖ := (hQ.norm_apply_le _).trans
      ((P'.le_of_opNorm_le hP.norm_deriv_le _).trans (mul_le_mul_of_nonneg_left hQu hp))
    exact (mul_le_mul_of_nonneg_right h₅ (norm_nonneg f)).trans_eq (mul_assoc _ _ _)
  rw [h₂]
  refine (abs_add_le _ _).trans (add_le_add ?_ h₄)
  rwa [abs_neg]

/-- Proposition 5.7, step 1 of the proof: the large term with the averages conjugated by the weight.
If `A - Q` is at most `δ`, also after one derivative on its argument, the change of the large term
is at most `δ p` times a number which depends on `j` and the size of `A`. -/
theorem norm_joinedBasicLarge_sub_le (hQ : JoinedBasicAverage X Q)
    (hP : JoinedBasicCoefficient X P P' p p) {A : H →L[ℝ] H} {a δ : ℝ} (ha : ‖A‖ ≤ a)
    (hA : ∀ ⦃u u' : H⦄, X u u' → X (A u) (A u')) (hδ : ∀ x, ‖A x - Q x‖ ≤ δ * ‖x‖)
    (hδ' : ∀ ⦃u u' : H⦄, X u u' → ‖A u' - Q u'‖ ≤ δ * ‖u‖) (hδ₀ : 0 ≤ δ) {j : ℝ} (hj : 0 ≤ j)
    {u u' : H} (hu : X u u') :
    ‖joinedBasicLarge A P P' j u u' - joinedBasicLarge Q P P' j u u'‖ ≤
      (a + 2 + j * (a + 1)) * (δ * p) * ‖u‖ := by
  have hp : 0 ≤ p := (norm_nonneg _).trans hP.norm_le
  have hAu : ‖A u‖ ≤ a * ‖u‖ := A.le_of_opNorm_le ha u
  have h₁ : ‖A (P (A u') + P' (A u)) - Q (P (A u') + P' (A u))‖ ≤ δ * (p * (a * ‖u‖)) :=
    (hδ' (hP.leibniz (hA hu))).trans (mul_le_mul_of_nonneg_left
      ((P.le_of_opNorm_le hP.norm_le _).trans (mul_le_mul_of_nonneg_left hAu hp)) hδ₀)
  have h₂ : ‖Q (P (A u' - Q u'))‖ ≤ p * (δ * ‖u‖) :=
    (hQ.norm_apply_le _).trans ((P.le_of_opNorm_le hP.norm_le _).trans
      (mul_le_mul_of_nonneg_left (hδ' hu) hp))
  have h₃ : ‖Q (P' (A u - Q u))‖ ≤ p * (δ * ‖u‖) :=
    (hQ.norm_apply_le _).trans ((P'.le_of_opNorm_le hP.norm_deriv_le _).trans
      (mul_le_mul_of_nonneg_left (hδ u) hp))
  have h₄ : ‖A (P' (A u)) - Q (P' (A u))‖ ≤ δ * (p * (a * ‖u‖)) :=
    (hδ _).trans (mul_le_mul_of_nonneg_left ((P'.le_of_opNorm_le hP.norm_deriv_le _).trans
      (mul_le_mul_of_nonneg_left hAu hp)) hδ₀)
  have h₅ : joinedBasicLarge A P P' j u u' - joinedBasicLarge Q P P' j u u' =
      (A (P (A u') + P' (A u)) - Q (P (A u') + P' (A u))) + Q (P (A u' - Q u')) +
        Q (P' (A u - Q u)) + j • ((A (P' (A u)) - Q (P' (A u))) + Q (P' (A u - Q u))) := by
    simp only [joinedBasicLarge, map_add, map_sub, smul_add, smul_sub]
    abel
  rw [h₅]
  have h₆ : ‖j • ((A (P' (A u)) - Q (P' (A u))) + Q (P' (A u - Q u)))‖ ≤
      j * (δ * (p * (a * ‖u‖)) + p * (δ * ‖u‖)) := by
    rw [norm_smul, Real.norm_of_nonneg hj]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₄ h₃)) hj
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₆).trans_eq (by ring))

end NLW
