module

public import NLW.Radial.JoinedLinearBasicLarge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer operator against the additional test

Proposition 5.7, step 3 of the proof, (5.41) and (5.36). The additional test is `S_τ u` with `S_τ =
Q S₀ Q`, where `S₀` is symmetric, bounded, and has a bounded commutator with the derivative `X =
∂ₓ`. For a symmetric coefficient `P` let `[S₀, P] X`, `[Q, P] X` and `[Q, S₀] X` be bounded, the
first two by the size of `P`. Then the radial divergence terms `X P u` and `X Q P Q u`, paired with
`S_τ u`, are bounded by the size of `P` times `‖u‖²`, without a derivative of `u`. The same holds
for a derivative `T u` and for a term of second order in a direction which commutes with `X`,
multiplied by a small coefficient.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The averaged test operator `S_τ = Q S₀ Q`. -/
@[expose] noncomputable def joinedBasicTest (Q S₀ : H →L[ℝ] H) : H →L[ℝ] H := Q.comp (S₀.comp Q)

private theorem skew_eq {R : H → H → Prop} (hR : SmallSkew R 0) {u u' v v' : H} (hu : R u u')
    (hv : R v v') : ⟪u', v⟫_ℝ + ⟪u, v'⟫_ℝ = 0 :=
  abs_nonpos_iff.1 ((hR hu hv).trans_eq (zero_mul _))

variable {X : H → H → Prop} {Q S₀ : H →L[ℝ] H} {s : ℝ}

/-- The test operator is symmetric, bounded, and has a bounded commutator with every derivative for
which this holds before the averages. -/
theorem smallTest_joinedBasicTest {ι : Type*} {R : ι → H → H → Prop}
    (hQ : ∀ i, JoinedBasicAverage (R i) Q) (hS : SmallTest R S₀ s) (hQ₀ : ‖Q‖ ≤ 1)
    (hQs : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ) : SmallTest R (joinedBasicTest Q S₀) s where
  norm_le := by
    have hs : 0 ≤ s := (norm_nonneg _).trans hS.norm_le
    refine (Q.opNorm_comp_le _).trans ?_
    refine (mul_le_mul hQ₀ ((S₀.opNorm_comp_le Q).trans (mul_le_mul hS.norm_le hQ₀ (norm_nonneg _)
      hs)) (norm_nonneg _) zero_le_one).trans_eq (by ring)
  symm x y := by
    change ⟪Q (S₀ (Q x)), y⟫_ℝ = ⟪x, Q (S₀ (Q y))⟫_ℝ
    rw [hQs, hS.symm, hQs]
  comm i u u' hu := by
    have hs : 0 ≤ s := (norm_nonneg _).trans hS.norm_le
    obtain ⟨v, hv, hvn⟩ := hS.comm i ((hQ i).deriv hu)
    refine ⟨Q v, (hQ i).deriv hv, ?_⟩
    change ‖Q v - Q (S₀ (Q u'))‖ ≤ _
    rw [← map_sub]
    exact ((hQ i).norm_apply_le _).trans (hvn.trans (mul_le_mul_of_nonneg_left
      ((hQ i).norm_apply_le u) hs))

/-- Proposition 5.7, step 3 of the proof: for symmetric `A` and `S` the pairing `(A X u, S u)` is
bounded by the commutators of `X` with `A` and `S` and by `[S, A] X`. -/
theorem abs_inner_deriv_test_le (hX : SmallSkew X 0) {A S : H →L[ℝ] H} {a s g : ℝ}
    (hA : ‖A‖ ≤ a) (hAs : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hAX : SmallComm X A a) (hS : ‖S‖ ≤ s)
    (hSs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (hSX : SmallComm X S s) (hg : SmallGain X S A g)
    (hg₀ : 0 ≤ g) {u u' : H} (hu : X u u') :
    |⟪A u', S u⟫_ℝ| ≤ (3 * (a * s) + g / 2) * ‖u‖ ^ 2 := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  have h₁ := abs_inner_small_parts_le hX le_rfl hA hAX ha hS hSX hs hu hu le_rfl le_rfl
  have h₂ := abs_inner_small_antisymm_le hX le_rfl hA hAs hAX ha hS hSs hSX hs hg hg₀ hu hu le_rfl
    le_rfl
  rw [← two_mul, abs_mul, abs_two] at h₂
  have h₃ : ⟪A u', S u⟫_ℝ = (⟪A u', S u⟫_ℝ + ⟪A u, S u'⟫_ℝ) - ⟪A u, S u'⟫_ℝ := by ring
  rw [h₃]
  refine (abs_sub _ _).trans ?_
  linarith only [h₁, h₂]

variable {P P' : H →L[ℝ] H} {p gS gQ gT : ℝ}

/-- `[Q, P] X` is bounded on `S₀ Q u`. -/
private theorem comm_after_test_le (hQ : JoinedBasicAverage X Q) (hP : ‖P‖ ≤ p)
    (hS : ‖S₀‖ ≤ s) (hSX : SmallComm X S₀ s) (hQP : SmallGain X Q P gQ) (hgQ : 0 ≤ gQ) {u u' : H}
    (hu : X u u') : ‖Q (P (S₀ (Q u'))) - P (Q (S₀ (Q u')))‖ ≤ (gQ * s + 2 * (p * s)) * ‖u‖ := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  have hp : 0 ≤ p := (norm_nonneg _).trans hP
  obtain ⟨v, hv, hvn⟩ := hSX (hQ.deriv hu)
  have hu₁ := hQ.norm_apply_le u
  have h₁ : ‖Q (P v) - P (Q v)‖ ≤ gQ * (s * ‖u‖) := (hQP hv).trans (mul_le_mul_of_nonneg_left
    ((S₀.le_of_opNorm_le hS _).trans (mul_le_mul_of_nonneg_left hu₁ hs)) hgQ)
  have hr : ‖v - S₀ (Q u')‖ ≤ s * ‖u‖ := hvn.trans (mul_le_mul_of_nonneg_left hu₁ hs)
  have h₂ : ‖Q (P (v - S₀ (Q u')))‖ ≤ p * (s * ‖u‖) := (hQ.norm_apply_le _).trans
    ((P.le_of_opNorm_le hP _).trans (mul_le_mul_of_nonneg_left hr hp))
  have h₃ : ‖P (Q (v - S₀ (Q u')))‖ ≤ p * (s * ‖u‖) := (P.le_of_opNorm_le hP _).trans
    (mul_le_mul_of_nonneg_left ((hQ.norm_apply_le _).trans hr) hp)
  have h₄ : Q (P (S₀ (Q u'))) - P (Q (S₀ (Q u'))) = (Q (P v) - P (Q v)) -
      (Q (P (v - S₀ (Q u'))) - P (Q (v - S₀ (Q u')))) := by
    simp only [map_sub]
    abel
  rw [h₄]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ ((norm_sub_le _ _).trans
    (add_le_add h₂ h₃))).trans_eq (by ring))

/-- The operator `[S_τ, P] X` is bounded. -/
private theorem gain_test_coefficient (hQ : JoinedBasicAverage X Q) (hP : ‖P‖ ≤ p)
    (hS : ‖S₀‖ ≤ s) (hSX : SmallComm X S₀ s) (hSP : SmallGain X S₀ P gS) (hgS : 0 ≤ gS)
    (hQP : SmallGain X Q P gQ) (hgQ : 0 ≤ gQ) :
    SmallGain X (joinedBasicTest Q S₀) P (2 * (gQ * s) + gS + 2 * (p * s)) := by
  intro u u' hu
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  have h₁ : ‖Q (S₀ (Q (P u') - P (Q u')))‖ ≤ s * (gQ * ‖u‖) := (hQ.norm_apply_le _).trans
    ((S₀.le_of_opNorm_le hS _).trans (mul_le_mul_of_nonneg_left (hQP hu) hs))
  have h₂ : ‖Q (S₀ (P (Q u')) - P (S₀ (Q u')))‖ ≤ gS * ‖u‖ := (hQ.norm_apply_le _).trans
    ((hSP (hQ.deriv hu)).trans (mul_le_mul_of_nonneg_left (hQ.norm_apply_le u) hgS))
  have h₃ := comm_after_test_le hQ hP hS hSX hQP hgQ hu
  have h₄ : joinedBasicTest Q S₀ (P u') - P (joinedBasicTest Q S₀ u') =
      Q (S₀ (Q (P u') - P (Q u'))) + Q (S₀ (P (Q u')) - P (S₀ (Q u'))) +
        (Q (P (S₀ (Q u'))) - P (Q (S₀ (Q u')))) := by
    change Q (S₀ (Q (P u'))) - P (Q (S₀ (Q u'))) = _
    simp only [map_sub]
    abel
  rw [h₄]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    h₃).trans_eq (by ring))

/-- Proposition 5.7, step 3 of the proof: the radial divergence term `X P u` of a coefficient
against the additional test. -/
theorem abs_inner_divergence_test_le (hX : SmallSkew X 0) (hQ : JoinedBasicAverage X Q)
    (hP : JoinedBasicCoefficient X P P' p p) (hS : SmallTest (fun _ : Unit => X) S₀ s)
    (hSP : SmallGain X S₀ P gS) (hgS : 0 ≤ gS) (hQP : SmallGain X Q P gQ) (hgQ : 0 ≤ gQ)
    {u u' : H} (hu : X u u') : |⟪P u' + P' u, joinedBasicTest Q S₀ u⟫_ℝ| ≤
      (5 * (p * s) + gQ * s + gS) * ‖u‖ ^ 2 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hS.norm_le
  have hp : 0 ≤ p := (norm_nonneg _).trans hP.norm_le
  have hT := smallTest_joinedBasicTest (fun _ : Unit => hQ) hS hQ.norm_le hQ.symm
  have hPX : SmallComm X P p := fun v v' hv => ⟨_, hP.leibniz hv, by
    rw [add_sub_cancel_left]
    exact P'.le_of_opNorm_le hP.norm_deriv_le v⟩
  have h₁ := abs_inner_deriv_test_le hX hP.norm_le hP.symm hPX hT.norm_le hT.symm (hT.comm ())
    (gain_test_coefficient hQ hP.norm_le hS.norm_le (hS.comm ()) hSP hgS hQP hgQ) (by positivity) hu
  have h₂ : |⟪P' u, joinedBasicTest Q S₀ u⟫_ℝ| ≤ (p * s) * ‖u‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul (P'.le_of_opNorm_le hP.norm_deriv_le u)
      ((joinedBasicTest Q S₀).le_of_opNorm_le hT.norm_le u) (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
  rw [inner_add_left]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ : 0 ≤ gS * ‖u‖ ^ 2 := by positivity
  linarith only [h₃]

/-- The operator `[S_τ, Q P Q] X` is bounded. -/
private theorem gain_test_averaged (hQ : JoinedBasicAverage X Q) (hP : ‖P‖ ≤ p) (hS : ‖S₀‖ ≤ s)
    (hSP : SmallGain X S₀ P gS) (hgS : 0 ≤ gS) (hQP : SmallGain X Q P gQ) (hgQ : 0 ≤ gQ)
    (hQS : SmallGain X Q S₀ gT) (hgT : 0 ≤ gT) :
    SmallGain X (joinedBasicTest Q S₀) (Q.comp (P.comp Q)) (2 * (s * gQ) + gS + 2 * (p * gT)) := by
  intro u u' hu
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  have hp : 0 ≤ p := (norm_nonneg _).trans hP
  have hx := hQ.deriv hu
  have hu₁ := hQ.norm_apply_le u
  have hu₂ := (hQ.norm_apply_le (Q u)).trans hu₁
  have hu₃ := (hQ.norm_apply_le (Q (Q u))).trans hu₂
  -- the commutator of the square of the average with an operator
  have hsq {B : H →L[ℝ] H} {g : ℝ} (hg₀ : 0 ≤ g) (hB : SmallGain X Q B g) :
      ‖Q (Q (B (Q u'))) - B (Q (Q (Q u')))‖ ≤ 2 * (g * ‖u‖) := by
    have h₁ : ‖Q (Q (B (Q u')) - B (Q (Q u')))‖ ≤ g * ‖u‖ := (hQ.norm_apply_le _).trans
      ((hB hx).trans (mul_le_mul_of_nonneg_left hu₁ hg₀))
    have h₂ : ‖Q (B (Q (Q u'))) - B (Q (Q (Q u')))‖ ≤ g * ‖u‖ :=
      (hB (hQ.deriv hx)).trans (mul_le_mul_of_nonneg_left hu₂ hg₀)
    have h₃ : Q (Q (B (Q u'))) - B (Q (Q (Q u'))) =
        Q (Q (B (Q u')) - B (Q (Q u'))) + (Q (B (Q (Q u'))) - B (Q (Q (Q u')))) := by
      rw [map_sub]
      abel
    rw [h₃]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)
  have h₁ : ‖S₀ (Q (Q (P (Q u'))) - P (Q (Q (Q u'))))‖ ≤ s * (2 * (gQ * ‖u‖)) :=
    (S₀.le_of_opNorm_le hS _).trans (mul_le_mul_of_nonneg_left (hsq hgQ hQP) hs)
  have h₂ : ‖S₀ (P (Q (Q (Q u')))) - P (S₀ (Q (Q (Q u'))))‖ ≤ gS * ‖u‖ :=
    (hSP (hQ.deriv (hQ.deriv hx))).trans (mul_le_mul_of_nonneg_left hu₃ hgS)
  have h₃ : ‖P (Q (Q (S₀ (Q u'))) - S₀ (Q (Q (Q u'))))‖ ≤ p * (2 * (gT * ‖u‖)) :=
    (P.le_of_opNorm_le hP _).trans (mul_le_mul_of_nonneg_left (hsq hgT hQS) hp)
  have h₄ : joinedBasicTest Q S₀ ((Q.comp (P.comp Q)) u') -
      (Q.comp (P.comp Q)) (joinedBasicTest Q S₀ u') =
        Q (S₀ (Q (Q (P (Q u'))) - P (Q (Q (Q u')))) +
          (S₀ (P (Q (Q (Q u')))) - P (S₀ (Q (Q (Q u'))))) -
            P (Q (Q (S₀ (Q u'))) - S₀ (Q (Q (Q u'))))) := by
    change Q (S₀ (Q (Q (P (Q u'))))) - Q (P (Q (Q (S₀ (Q u'))))) = _
    simp only [map_sub, map_add]
    abel
  rw [h₄]
  exact (hQ.norm_apply_le _).trans ((norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₂)) h₃).trans_eq (by ring)))

/-- Proposition 5.7, step 3 of the proof: the averaged large term `X Q P Q u + j Q P' Q u` against
the additional test. -/
theorem abs_inner_joinedBasicLarge_test_le (hX : SmallSkew X 0) (hQ : JoinedBasicAverage X Q)
    (hP : JoinedBasicCoefficient X P P' p p) (hS : SmallTest (fun _ : Unit => X) S₀ s)
    (hSP : SmallGain X S₀ P gS) (hgS : 0 ≤ gS) (hQP : SmallGain X Q P gQ) (hgQ : 0 ≤ gQ)
    (hQS : SmallGain X Q S₀ gT) (hgT : 0 ≤ gT) {j : ℝ} (hj : 0 ≤ j) {u u' : H} (hu : X u u') :
    |⟪joinedBasicLarge Q P P' j u u', joinedBasicTest Q S₀ u⟫_ℝ| ≤
      ((4 + j) * (p * s) + s * gQ + gS + p * gT) * ‖u‖ ^ 2 := by
  have hs : 0 ≤ s := (norm_nonneg _).trans hS.norm_le
  have hp : 0 ≤ p := (norm_nonneg _).trans hP.norm_le
  have hT := smallTest_joinedBasicTest (fun _ : Unit => hQ) hS hQ.norm_le hQ.symm
  have hle {B : H →L[ℝ] H} (hB : ‖B‖ ≤ p) (v : H) : ‖Q (B (Q v))‖ ≤ p * ‖v‖ :=
    (hQ.norm_apply_le _).trans ((B.le_of_opNorm_le hB _).trans
      (mul_le_mul_of_nonneg_left (hQ.norm_apply_le v) hp))
  have hA : ‖Q.comp (P.comp Q)‖ ≤ p := ContinuousLinearMap.opNorm_le_bound _ hp (hle hP.norm_le)
  have hAs (x y : H) : ⟪(Q.comp (P.comp Q)) x, y⟫_ℝ = ⟪x, (Q.comp (P.comp Q)) y⟫_ℝ := by
    change ⟪Q (P (Q x)), y⟫_ℝ = ⟪x, Q (P (Q y))⟫_ℝ
    rw [hQ.symm, hP.symm, hQ.symm]
  have hAX : SmallComm X (Q.comp (P.comp Q)) p := fun v v' hv =>
    ⟨_, hQ.deriv (hP.leibniz (hQ.deriv hv)), by
      change ‖Q (P (Q v') + P' (Q v)) - Q (P (Q v'))‖ ≤ _
      rw [map_add, add_sub_cancel_left]
      exact hle hP.norm_deriv_le v⟩
  have h₁ := abs_inner_deriv_test_le hX hA hAs hAX hT.norm_le hT.symm (hT.comm ())
    (gain_test_averaged hQ hP.norm_le hS.norm_le hSP hgS hQP hgQ hQS hgT) (by positivity) hu
  have h₂ : |⟪Q (P' (Q u)), joinedBasicTest Q S₀ u⟫_ℝ| ≤ (p * s) * ‖u‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hle hP.norm_deriv_le u)
      ((joinedBasicTest Q S₀).le_of_opNorm_le hT.norm_le u) (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
  have h₃ : ⟪joinedBasicLarge Q P P' j u u', joinedBasicTest Q S₀ u⟫_ℝ =
      ⟪(Q.comp (P.comp Q)) u', joinedBasicTest Q S₀ u⟫_ℝ +
        (1 + j) * ⟪Q (P' (Q u)), joinedBasicTest Q S₀ u⟫_ℝ := by
    rw [joinedBasicLarge, map_add, inner_add_left, inner_add_left, real_inner_smul_left]
    change _ = ⟪Q (P (Q u')), joinedBasicTest Q S₀ u⟫_ℝ + _
    ring
  have h₄ : |(1 + j) * ⟪Q (P' (Q u)), joinedBasicTest Q S₀ u⟫_ℝ| ≤
      (1 + j) * ((p * s) * ‖u‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + j)]
    exact mul_le_mul_of_nonneg_left h₂ (by linarith)
  rw [h₃]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₄).trans ?_)
  have h₅ : 0 ≤ gS * ‖u‖ ^ 2 := by positivity
  linarith only [h₅]

/-- Proposition 5.7, step 3 of the proof: a derivative `T u` which commutes with the averages,
against the additional test. -/
theorem abs_inner_time_test_le {T : H → H → Prop} (hT : SmallSkew T 0) {S : H →L[ℝ] H}
    (hSs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (hST : SmallComm T S s) {u t : H} (hu : T u t) :
    |⟪t, S u⟫_ℝ| ≤ s / 2 * ‖u‖ ^ 2 := by
  obtain ⟨v, hv, hvn⟩ := hST hu
  have h₁ := skew_eq hT hu hv
  have h₂ : ⟪u, S t⟫_ℝ = ⟪t, S u⟫_ℝ := by rw [← hSs, real_inner_comm]
  have h₃ : ⟪t, S u⟫_ℝ = -⟪u, v - S t⟫_ℝ / 2 := by
    rw [inner_sub_right, h₂]
    linarith only [h₁]
  have h₄ : |⟪u, v - S t⟫_ℝ| ≤ s * ‖u‖ ^ 2 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hvn (norm_nonneg u)).trans_eq (by ring))
  rw [h₃, abs_div, abs_neg, abs_two]
  linarith only [h₄]

/-- Proposition 5.7, step 3 of the proof (the terms with `b_J - 1`): a term `B R g` of second order,
where `g = R f` and `u = X f`, against the additional test. The coefficient `B` has size `b` and
commutes with `R` up to the same size; no second derivative of the field enters. -/
theorem abs_inner_second_test_le {R : H → H → Prop} {κ : ℝ} (hX : SmallSkew X 0)
    (hR : SmallSkew R κ) (hκ : 0 ≤ κ) {B S : H →L[ℝ] H} {b g N : ℝ} (hB : ‖B‖ ≤ b)
    (hBs : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) (hBX : SmallComm X B b) (hBR : SmallComm R B b)
    (hS : ‖S‖ ≤ s) (hSs : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ) (hSX : SmallComm X S s)
    (hSR : SmallComm R S s) (hgain : SmallGain X S B g) (hg : 0 ≤ g) {v v' w u : H}
    (hv : R v v') (hu : R u w) (hvw : X v w) (hvN : ‖v‖ ≤ N) (huN : ‖u‖ ≤ N) :
    |⟪B v', S u⟫_ℝ| ≤ ((3 + κ) * (b * s) + g / 2) * N ^ 2 := by
  have hb : 0 ≤ b := (norm_nonneg _).trans hB
  have hs : 0 ≤ s := (norm_nonneg _).trans hS
  have h₁ := abs_inner_small_parts_le hR hκ hB hBR hb hS hSR hs hv hu hvN huN
  have h₂ := abs_inner_small_antisymm_le hX le_rfl hB hBs hBX hb hS hSs hSX hs hgain hg hvw hvw hvN
    hvN
  rw [← two_mul, abs_mul, abs_two] at h₂
  have h₃ : ⟪B v', S u⟫_ℝ = (⟪B v', S u⟫_ℝ + ⟪B v, S w⟫_ℝ) - ⟪B v, S w⟫_ℝ := by ring
  rw [h₃]
  refine (abs_sub _ _).trans ?_
  linarith only [h₁, h₂]

end NLW
