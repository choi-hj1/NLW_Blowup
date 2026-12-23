module

public import NLW.Radial.PrincipalSmallKernel

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pairing for an averaged small operator of second order

Lemma 5.6, (5.38), with the averages on the two sides of the operator. The derivatives are taken
along finitely many flows. An average `Q` is a symmetric contraction that commutes with all these
derivatives and for which `[Q, B] Y_k` is bounded, uniformly in the width, when `B` is Lipschitz
along the flows and `Y_k` is one of the test derivatives. The averaged operator `Q E Q` then has the
coefficients `Q e i j Q`, and the bound of `PrincipalSmallCore` applies to it with constants
independent of the width. The identity is such an average, so the width zero is included.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Finitely many derivatives along flows, each corrected by the logarithmic
derivative of the density. -/
structure SmallFrame (ι H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  /-- The flows of the fields. -/
  flow : ι → AcousticTranslationFlow H
  /-- The logarithmic derivatives of the density. -/
  weight : ι → H →L[ℝ] H

/-- The derivative with index `i` on fields multiplied by the density. -/
@[expose] def SmallFrame.deriv (Y : SmallFrame ι H) (i : ι) : H → H → Prop :=
  flowDeriv (Y.flow i) (Y.weight i)

/-- An average for the test derivatives in `D`: a symmetric contraction commuting
with the flows and the density, with `[Q, B] Y_k` bounded by `M β` when `B` is
Lipschitz along the flows with constant `β` and `k ∈ D`. -/
structure SmallAverage (Y : SmallFrame ι H) (D : Set ι) (M : ℝ) (Q : H →L[ℝ] H) : Prop where
  /-- The average is a contraction. -/
  norm_le : ‖Q‖ ≤ 1
  /-- The average is symmetric. -/
  symm : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ
  /-- The average commutes with the flows. -/
  comm_flow : ∀ i t u, (Y.flow i).act t (Q u) = Q ((Y.flow i).act t u)
  /-- The average commutes with the logarithmic derivatives of the density. -/
  comm_weight : ∀ i u, Q (Y.weight i u) = Y.weight i (Q u)
  /-- The commutator with a Lipschitz operator gains a test derivative. -/
  gain : ∀ ⦃B : H →L[ℝ] H⦄ ⦃β : ℝ⦄, 0 ≤ β → (∀ i, SmallLip (Y.flow i) B β) →
    ∀ k ∈ D, SmallGain (Y.deriv k) Q B (M * β)

/-- A small operator of second order with Lipschitz principal coefficients. -/
structure SmallCoefficients (Y : SmallFrame ι H) (e : ι → ι → H →L[ℝ] H) (b : ι → H →L[ℝ] H)
    (c : H →L[ℝ] H) (δ : ℝ) : Prop where
  /-- The array is symmetric. -/
  array_symm : ∀ i j, e i j = e j i
  /-- Every coefficient is a symmetric operator. -/
  symm : ∀ i j x y, ⟪e i j x, y⟫_ℝ = ⟪x, e i j y⟫_ℝ
  /-- The size of the principal coefficients. -/
  norm_principal : ∀ i j, ‖e i j‖ ≤ δ
  /-- The principal coefficients are Lipschitz along the flows. -/
  lip : ∀ k i j, SmallLip (Y.flow k) (e i j) δ
  /-- The principal coefficients commute with the density. -/
  comm_weight : ∀ k i j u, e i j (Y.weight k u) = Y.weight k (e i j u)
  /-- The size of the first-order coefficients. -/
  norm_first : ∀ i, ‖b i‖ ≤ δ
  /-- The size of the zeroth-order coefficient. -/
  norm_zeroth : ‖c‖ ≤ δ

/-- A symmetric test operator of size `P`, Lipschitz along the flows. -/
structure SmallMultiplier (Y : SmallFrame ι H) (S : H →L[ℝ] H) (P : ℝ) : Prop where
  /-- The size of the operator. -/
  norm_le : ‖S‖ ≤ P
  /-- The operator is symmetric. -/
  symm : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ
  /-- The commutators with the flows. -/
  lip : ∀ i, SmallLip (Y.flow i) S P

variable {Y : SmallFrame ι H} {D : Set ι} {M : ℝ} {Q : H →L[ℝ] H}

private theorem norm_mul_le_of {A : H →L[ℝ] H} {a : ℝ} (hA : ‖A‖ ≤ a) (u : H) :
    ‖A u‖ ≤ a * ‖u‖ := A.le_of_opNorm_le hA u

theorem SmallGain.symm {R : H → H → Prop} {A B : H →L[ℝ] H} {c : ℝ} (h : SmallGain R A B c) :
    SmallGain R B A c := fun u u' hu => by
  rw [norm_sub_rev]
  exact h hu

theorem SmallGain.mono {R : H → H → Prop} {A B : H →L[ℝ] H} {c d : ℝ} (h : SmallGain R A B c)
    (hcd : c ≤ d) : SmallGain R A B d := fun _ _ hu =>
  (h hu).trans (mul_le_mul_of_nonneg_right hcd (norm_nonneg _))

/-- The identity is an average, with no commutator. -/
theorem smallAverage_id (Y : SmallFrame ι H) (D : Set ι) {M : ℝ} (hM : 0 ≤ M) :
    SmallAverage Y D M (ContinuousLinearMap.id ℝ H) where
  norm_le := ContinuousLinearMap.norm_id_le
  symm _ _ := rfl
  comm_flow _ _ _ := rfl
  comm_weight _ _ := rfl
  gain B β hβ _ k _ u u' _ := by
    simp only [ContinuousLinearMap.id_apply, sub_self, norm_zero]
    positivity

theorem SmallAverage.deriv (hQ : SmallAverage Y D M Q) {i : ι} {u u' : H} (h : Y.deriv i u u') :
    Y.deriv i (Q u) (Q u') := by
  change HasDerivAt (fun t => (Y.flow i).act t (Q u)) (Q u' + Y.weight i (Q u)) 0
  simp only [hQ.comm_flow, ← hQ.comm_weight, ← map_add]
  exact Q.hasFDerivAt.comp_hasDerivAt 0 h

theorem SmallAverage.norm_apply_le (hQ : SmallAverage Y D M Q) (u : H) : ‖Q u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using Q.le_of_opNorm_le hQ.norm_le u

theorem SmallAverage.jet (hQ : SmallAverage Y D M Q) {F : H} {u : ι → H} {w : ι → ι → H}
    (h : SmallJet Y.deriv F u w) :
    SmallJet Y.deriv (Q F) (fun i => Q (u i)) (fun i j => Q (w i j)) where
  first i := hQ.deriv (h.first i)
  second i j := hQ.deriv (h.second i j)

/-- Averages on both sides preserve the Lipschitz constant along the flows. -/
theorem SmallAverage.lip (hQ : SmallAverage Y D M Q) {B : H →L[ℝ] H} {β : ℝ} (hβ : 0 ≤ β) {i : ι}
    (hB : SmallLip (Y.flow i) B β) : SmallLip (Y.flow i) (Q.comp (B.comp Q)) β := fun t u => by
  have h : (Y.flow i).act t (Q (B (Q u))) - Q (B (Q ((Y.flow i).act t u))) =
      Q ((Y.flow i).act t (B (Q u)) - B ((Y.flow i).act t (Q u))) := by
    rw [hQ.comm_flow, map_sub, hQ.comm_flow]
  change ‖(Y.flow i).act t (Q (B (Q u))) - Q (B (Q ((Y.flow i).act t u)))‖ ≤ _
  rw [h]
  exact (hQ.norm_apply_le _).trans ((hB t _).trans
    (mul_le_mul_of_nonneg_left (hQ.norm_apply_le u) (by positivity)))

theorem SmallAverage.norm_conj_le (hQ : SmallAverage Y D M Q) {B : H →L[ℝ] H} {β : ℝ}
    (hB : ‖B‖ ≤ β) : ‖Q.comp (B.comp Q)‖ ≤ β :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hB) fun u =>
    (hQ.norm_apply_le _).trans ((norm_mul_le_of hB _).trans
      (mul_le_mul_of_nonneg_left (hQ.norm_apply_le u) ((norm_nonneg _).trans hB)))

theorem SmallAverage.symm_conj (hQ : SmallAverage Y D M Q) {B : H →L[ℝ] H}
    (hB : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B y⟫_ℝ) (x y : H) :
    ⟪Q.comp (B.comp Q) x, y⟫_ℝ = ⟪x, Q.comp (B.comp Q) y⟫_ℝ := by
  change ⟪Q (B (Q x)), y⟫_ℝ = ⟪x, Q (B (Q y))⟫_ℝ
  rw [hQ.symm, hB, hQ.symm]

variable [CompleteSpace H]

/-- Averages on both sides of an operator preserve the gain of one test derivative
in its commutator with a Lipschitz operator. -/
theorem SmallAverage.gain_conj (hQ : SmallAverage Y D M Q) {A B : H →L[ℝ] H} {a b g : ℝ}
    (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) (hAl : ∀ i, SmallLip (Y.flow i) A a)
    (hBl : ∀ i, SmallLip (Y.flow i) B b) {k : ι} (hk : k ∈ D) (hL : Y.weight k = 0) (hM : 0 ≤ M)
    (hg₀ : 0 ≤ g) (hg : SmallGain (Y.deriv k) A B g) :
    SmallGain (Y.deriv k) A (Q.comp (B.comp Q)) (g + (2 * M + 2) * (a * b)) := by
  intro u u' hu
  have ha : 0 ≤ a := (norm_nonneg _).trans hA
  have hb : 0 ≤ b := (norm_nonneg _).trans hB
  have hv := hQ.deriv hu
  have hvn := hQ.norm_apply_le u
  obtain ⟨p, hp, hpn⟩ := (hBl k).smallComm (L := Y.weight k) (d := 0)
    (fun u => by simp [hL]) hv
  rw [add_zero] at hpn
  -- the three commutators
  have h₁ : ‖A (Q p) - Q (A p)‖ ≤ M * a * (b * ‖u‖) := by
    rw [norm_sub_rev]
    exact (hQ.gain ha hAl k hk hp).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le_of hB _).trans (mul_le_mul_of_nonneg_left hvn hb)) (by positivity))
  have h₂ : ‖A (Q (B (Q u') - p)) - Q (A (B (Q u') - p))‖ ≤ 2 * (a * (b * ‖u‖)) := by
    have h : ‖B (Q u') - p‖ ≤ b * ‖u‖ := by
      rw [norm_sub_rev]
      exact hpn.trans (mul_le_mul_of_nonneg_left hvn hb)
    have h' := (norm_mul_le_of hA (Q (B (Q u') - p))).trans
      (mul_le_mul_of_nonneg_left ((hQ.norm_apply_le _).trans h) ha)
    have h'' := (hQ.norm_apply_le (A (B (Q u') - p))).trans ((norm_mul_le_of hA _).trans
      (mul_le_mul_of_nonneg_left h ha))
    exact (norm_sub_le _ _).trans ((add_le_add h' h'').trans_eq (by ring))
  have h₃ : ‖Q (A (B (Q u')) - B (A (Q u')))‖ ≤ g * ‖u‖ :=
    (hQ.norm_apply_le _).trans ((hg hv).trans (mul_le_mul_of_nonneg_left hvn hg₀))
  have h₄ : ‖Q (B (A (Q u') - Q (A u')))‖ ≤ b * (M * a * ‖u‖) := by
    refine (hQ.norm_apply_le _).trans ((norm_mul_le_of hB _).trans
      (mul_le_mul_of_nonneg_left ?_ hb))
    rw [norm_sub_rev]
    exact hQ.gain ha hAl k hk hu
  have he : A (Q.comp (B.comp Q) u') - Q.comp (B.comp Q) (A u') =
      ((A (Q p) - Q (A p)) + (A (Q (B (Q u') - p)) - Q (A (B (Q u') - p)))) +
        Q (A (B (Q u')) - B (A (Q u'))) + Q (B (A (Q u') - Q (A u'))) := by
    simp only [ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [he]
  calc
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)
    _ = _ := by ring

end NLW
