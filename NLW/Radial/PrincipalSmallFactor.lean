module

public import NLW.Radial.PrincipalSmallRegular
public import NLW.Radial.PrincipalSmallWidth

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of averages of the same width

Section 5.4, (5.36), and Lemma B.1(ii). The average `Π_τ` is the product of averages in `x`, the
torus and the rotations. A factor of width `τ` has the property that `B' S - S B` is at most a
constant times `τ` for a test operator `S`, and that this difference allows one derivative. The
product of such a factor with the average along `∂ₓ` or `∂_Ω` gains the derivative along that flow,
uniformly in the width. The width zero is included.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A factor `B` of width `τ` of the average on weighted fields, with adjoint `B'`. -/
structure SmallRegularFactor (Y : SmallFrame ι H) (Z : κ → AcousticTranslationFlow H)
    (τ M : ℝ) (B B' : H →L[ℝ] H) : Prop where
  /-- The factor is bounded. -/
  norm_le : ‖B‖ ≤ M
  /-- The adjoint is bounded. -/
  norm_adj_le : ‖B'‖ ≤ M
  /-- `B'` is the adjoint of `B`. -/
  adj : ∀ x y, ⟪B x, y⟫_ℝ = ⟪x, B' y⟫_ℝ
  /-- The factor commutes with the derivatives. -/
  deriv : ∀ i u u', Y.deriv i u u' → Y.deriv i (B u) (B u')
  /-- The commutators of the adjoint with the derivatives are bounded. -/
  adj_comm : ∀ i, SmallComm (Y.deriv i) B' M
  /-- The operator `B' S - S B` costs the width. -/
  width : ∀ ⦃S : H →L[ℝ] H⦄ ⦃P : ℝ⦄, SmallTestOperator Y Z S P →
    ‖B'.comp S - S.comp B‖ ≤ M * P * |τ|
  /-- The operator `B' S - S B` allows one derivative. -/
  comm : ∀ ⦃S : H →L[ℝ] H⦄ ⦃P : ℝ⦄, SmallTestOperator Y Z S P →
    ∀ i, SmallComm (Y.deriv i) (B'.comp S - S.comp B) (M * P)

variable {Y : SmallFrame ι H} {Z : κ → AcousticTranslationFlow H} {D : Set ι} {τ M : ℝ}

theorem SmallFrame.deriv_add (Y : SmallFrame ι H) {i : ι} {u u' v v' : H} (hu : Y.deriv i u u')
    (hv : Y.deriv i v v') : Y.deriv i (u + v) (u' + v') := by
  have h₁ : HasDerivAt (fun t => (Y.flow i).act t u) (u' + Y.weight i u) 0 := hu
  have h₂ : HasDerivAt (fun t => (Y.flow i).act t v) (v' + Y.weight i v) 0 := hv
  change HasDerivAt (fun t => (Y.flow i).act t (u + v)) (u' + v' + Y.weight i (u + v)) 0
  simp only [map_add]
  refine (h₁.add h₂).congr_deriv ?_
  abel

theorem SmallFrame.deriv_sub (Y : SmallFrame ι H) {i : ι} {u u' v v' : H} (hu : Y.deriv i u u')
    (hv : Y.deriv i v v') : Y.deriv i (u - v) (u' - v') := by
  have h₁ : HasDerivAt (fun t => (Y.flow i).act t u) (u' + Y.weight i u) 0 := hu
  have h₂ : HasDerivAt (fun t => (Y.flow i).act t v) (v' + Y.weight i v) 0 := hv
  change HasDerivAt (fun t => (Y.flow i).act t (u - v)) (u' - v' + Y.weight i (u - v)) 0
  simp only [map_sub]
  refine (h₁.sub h₂).congr_deriv ?_
  abel

/-- The composition of two operators that allow one derivative. -/
theorem SmallComm.comp {R : H → H → Prop} {A B : H →L[ℝ] H} {a b : ℝ} (hA : SmallComm R A a)
    (hB : SmallComm R B b) (ha : 0 ≤ a) : SmallComm R (A.comp B) (a * ‖B‖ + ‖A‖ * b) := by
  intro u u' hu
  obtain ⟨v, hv, hvn⟩ := hB hu
  obtain ⟨p, hp, hpn⟩ := hA hv
  refine ⟨p, hp, ?_⟩
  have h : p - (A.comp B) u' = (p - A v) + A (v - B u') := by
    change p - A (B u') = _
    rw [map_sub, sub_add_sub_cancel]
  rw [h]
  have h₁ := hpn.trans (mul_le_mul_of_nonneg_left (B.le_opNorm u) ha)
  have h₂ := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hvn (norm_nonneg A))
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem SmallComm.mono {R : H → H → Prop} {A : H →L[ℝ] H} {a b : ℝ} (hA : SmallComm R A a)
    (hab : a ≤ b) : SmallComm R A b := fun _ _ hu =>
  let ⟨v, hv, hvn⟩ := hA hu
  ⟨v, hv, hvn.trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))⟩

theorem SmallComm.sub {A B : H →L[ℝ] H} {a b : ℝ} {i : ι} (hA : SmallComm (Y.deriv i) A a)
    (hB : SmallComm (Y.deriv i) B b) : SmallComm (Y.deriv i) (A - B) (a + b) := by
  intro u u' hu
  obtain ⟨v, hv, hvn⟩ := hA hu
  obtain ⟨p, hp, hpn⟩ := hB hu
  refine ⟨v - p, Y.deriv_sub hv hp, ?_⟩
  have h : v - p - (A - B) u' = (v - A u') - (p - B u') := by
    change v - p - (A u' - B u') = _
    abel
  rw [h]
  exact (norm_sub_le _ _).trans ((add_le_add hvn hpn).trans_eq (by ring))

theorem SmallComm.add {A B : H →L[ℝ] H} {a b : ℝ} {i : ι} (hA : SmallComm (Y.deriv i) A a)
    (hB : SmallComm (Y.deriv i) B b) : SmallComm (Y.deriv i) (A + B) (a + b) := by
  intro u u' hu
  obtain ⟨v, hv, hvn⟩ := hA hu
  obtain ⟨p, hp, hpn⟩ := hB hu
  refine ⟨v + p, Y.deriv_add hv hp, ?_⟩
  have h : v + p - (A + B) u' = (v - A u') + (p - B u') := by
    change v + p - (A u' + B u') = _
    abel
  rw [h]
  exact (norm_add_le _ _).trans ((add_le_add hvn hpn).trans_eq (by ring))

/-- An operator commuting with the derivative has commutator zero with it. -/
theorem smallComm_of_deriv {R : H → H → Prop} {A : H →L[ℝ] H}
    (h : ∀ u u', R u u' → R (A u) (A u')) : SmallComm R A 0 := fun u u' hu =>
  ⟨A u', h u u' hu, by rw [sub_self, norm_zero, zero_mul]⟩

variable {B B' : H →L[ℝ] H}

private theorem factor_split {A A' S : H →L[ℝ] H} (h : ∀ u, A (B u) = B (A u)) :
    (B'.comp A').comp S - S.comp (A.comp B) =
      B'.comp (A'.comp S - S.comp A) + (B'.comp S - S.comp B).comp A := by
  ext1 u
  change B' (A' (S u)) - S (A (B u)) = B' (A' (S u) - S (A u)) + (B' (S (A u)) - S (B (A u)))
  rw [map_sub, sub_add_sub_cancel, h]

/-- The product of two commuting factors of the same width. -/
theorem SmallRegularFactor.mul {M₁ : ℝ} {A A' : H →L[ℝ] H} (hA : SmallRegularFactor Y Z τ M₁ A A')
    (hB : SmallRegularFactor Y Z τ M B B') (h : ∀ u, A (B u) = B (A u)) (h₁ : 0 ≤ M₁)
    (h₀ : 0 ≤ M) : SmallRegularFactor Y Z τ (4 * M₁ * M) (A.comp B) (B'.comp A') := by
  have hMM := mul_nonneg h₁ h₀
  refine ⟨?_, ?_, fun x y => ?_, fun i u u' hu => hA.deriv i _ _ (hB.deriv i _ _ hu), ?_, ?_, ?_⟩
  · have h₂ := (A.opNorm_comp_le B).trans (mul_le_mul hA.norm_le hB.norm_le (norm_nonneg _) h₁)
    linarith only [h₂, hMM]
  · have h₂ := (B'.opNorm_comp_le A').trans
      (mul_le_mul hB.norm_adj_le hA.norm_adj_le (norm_nonneg _) h₀)
    linarith only [h₂, hMM]
  · change ⟪A (B x), y⟫_ℝ = ⟪x, B' (A' y)⟫_ℝ
    rw [hA.adj, hB.adj]
  · intro i
    refine ((hB.adj_comm i).comp (hA.adj_comm i) h₀).mono ?_
    have h₂ := mul_le_mul_of_nonneg_left hA.norm_adj_le h₀
    have h₃ := mul_le_mul_of_nonneg_right hB.norm_adj_le h₁
    linarith only [h₂, h₃, hMM]
  · intro S P hS
    have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    rw [factor_split h]
    have h₂ := (B'.opNorm_comp_le (A'.comp S - S.comp A)).trans
      (mul_le_mul hB.norm_adj_le (hA.width hS) (norm_nonneg _) h₀)
    have h₃ := ((B'.comp S - S.comp B).opNorm_comp_le A).trans
      (mul_le_mul (hB.width hS) hA.norm_le (norm_nonneg _) (by positivity))
    have h₄ : 0 ≤ M * (M₁ * P * |τ|) := by positivity
    exact (norm_add_le _ _).trans (by linarith only [h₂, h₃, h₄])
  · intro S P hS i
    have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    rw [factor_split h]
    have hT : ‖A'.comp S - S.comp A‖ ≤ 2 * M₁ * P := by
      have h₂ := (A'.opNorm_comp_le S).trans
        (mul_le_mul hA.norm_adj_le hS.norm_le (norm_nonneg _) h₁)
      have h₃ := (S.opNorm_comp_le A).trans (mul_le_mul hS.norm_le hA.norm_le (norm_nonneg _) hP)
      exact (norm_sub_le _ _).trans ((add_le_add h₂ h₃).trans_eq (by ring))
    refine (((hB.adj_comm i).comp (hA.comm hS i) h₀).add ((hB.comm hS i).comp
      (smallComm_of_deriv (hA.deriv i)) (mul_nonneg h₀ hP))).mono ?_
    have h₂ := mul_le_mul_of_nonneg_left hT h₀
    have h₃ := mul_le_mul_of_nonneg_right hB.norm_adj_le (mul_nonneg h₁ hP)
    have h₄ := mul_le_mul_of_nonneg_left hA.norm_le (mul_nonneg h₀ hP)
    linarith only [h₂, h₃, h₄]

variable [CompleteSpace H] {Λ : ℝ}

/-- A symmetric contraction that commutes with the flows and the density, and whose
commutators with the test operators cost the width. -/
theorem smallRegularFactor_of_comm {M₀ : ℝ} {A : H →L[ℝ] H} (hA : ‖A‖ ≤ 1)
    (hsymm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ)
    (hflow : ∀ i t u, (Y.flow i).act t (A u) = A ((Y.flow i).act t u))
    (hweight : ∀ i u, A (Y.weight i u) = Y.weight i (A u))
    (hcomm : ∀ ⦃S : H →L[ℝ] H⦄ ⦃P : ℝ⦄, SmallTestOperator Y Z S P →
      ∀ u, ‖A (S u) - S (A u)‖ ≤ M₀ * P * |τ| * ‖u‖)
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (hM₀ : 0 ≤ M₀) :
    SmallRegularFactor Y Z τ (2 + 4 * Λ + M₀) A A := by
  have hderiv (i : ι) (u u' : H) (h : Y.deriv i u u') : Y.deriv i (A u) (A u') := by
    change HasDerivAt (fun t => (Y.flow i).act t (A u)) (A u' + Y.weight i (A u)) 0
    simp only [hflow, ← hweight, ← map_add]
    exact A.hasFDerivAt.comp_hasDerivAt 0 h
  have h₁ : (1 : ℝ) ≤ 2 + 4 * Λ + M₀ := by linarith
  refine ⟨hA.trans h₁, hA.trans h₁, hsymm, hderiv, fun i =>
    (smallComm_of_deriv (hderiv i)).mono (by positivity), fun S P hS => ?_, fun S P hS i => ?_⟩
  · have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    refine (hcomm hS u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
    have h₂ : M₀ * (P * |τ|) ≤ (2 + 4 * Λ + M₀) * (P * |τ|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith only [h₂]
  · have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
    have hSc := (hS.toSmallMultiplier.smallTest hΛ le_rfl
      (le_add_of_nonneg_right (by positivity))).comm i
    refine (((smallComm_of_deriv (hderiv i)).comp hSc le_rfl).sub
      (hSc.comp (smallComm_of_deriv (hderiv i)) (by positivity))).mono ?_
    have h₂ : ‖A‖ * (P + 2 * Λ * P) ≤ 1 * (P + 2 * Λ * P) :=
      mul_le_mul_of_nonneg_right hA (by positivity)
    linarith only [h₂, mul_nonneg hM₀ hP]

/-- A symmetric factor that commutes with the flows and the density. -/
theorem SmallFactor.regular {M₀ : ℝ} {A : H →L[ℝ] H} (hA : SmallFactor Y τ M₀ A)
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (hM₀ : 0 ≤ M₀) :
    SmallRegularFactor Y Z τ (2 + 4 * Λ + M₀) A A :=
  smallRegularFactor_of_comm hA.norm_le hA.symm hA.comm_flow hA.comm_weight
    (fun _ _ hS => hA.comm ((norm_nonneg _).trans hS.norm_le) hS.lip) hΛ hΛ₀ hM₀

/-- The identity is a factor of every width. -/
theorem smallRegularFactor_id (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (τ : ℝ) :
    SmallRegularFactor Y Z τ (2 + 4 * Λ) (ContinuousLinearMap.id ℝ H)
      (ContinuousLinearMap.id ℝ H) := by
  have h := (smallFactor_id Y τ le_rfl).regular (Z := Z) hΛ hΛ₀ le_rfl
  rwa [add_zero] at h

variable (k : AcousticAverageProfile)

/-- The constant of the average along a central flow times a factor with constant `M`. -/
@[expose] noncomputable def smallFactorConstant (Λ M : ℝ) : ℝ :=
  (4 * (3 + 4 * Λ) + k.radialDerivativeMass + k.radialCommutatorConstant + 1) * M

/-- The average along a central flow times a factor of the same width. -/
theorem SmallRegularFactor.average_mul {r : ι} (hr : Y.Central r)
    (hB : SmallRegularFactor Y Z τ M B B')
    (hc : ∀ t u, (Y.flow r).act t (B u) = B ((Y.flow r).act t u))
    (hc' : ∀ t u, (Y.flow r).act t (B' u) = B' ((Y.flow r).act t u))
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (hM : 0 ≤ M) :
    SmallRegularFactor Y Z τ (4 * (3 + 4 * Λ) * M) (((Y.flow r).average k τ).comp B)
      (((Y.flow r).average k τ).comp B') := by
  let A := (Y.flow r).average k τ
  have hA : SmallRegularFactor Y Z τ (3 + 4 * Λ) A A := by
    have h := (smallFactor_average k hr τ).regular (Z := Z) hΛ hΛ₀ zero_le_one
    rwa [show 2 + 4 * Λ + 1 = 3 + 4 * Λ by ring] at h
  have hAB (u : H) : A (B u) = B (A u) := average_apply_comm k hc τ u
  have hAB' : B'.comp A = A.comp B' := by
    ext1 u
    exact (average_apply_comm k hc' τ u).symm
  have hm := hA.mul hB hAB (by positivity) hM
  rwa [hAB'] at hm

/-- Section 5.4, (5.36): the average along a central flow `r` times a factor of the same width is an
average for the test derivative `Y_r`, uniformly in the width. -/
theorem SmallRegularFactor.regularizer {r : ι} (hr : Y.Central r)
    (hB : SmallRegularFactor Y Z τ M B B')
    (hc : ∀ t u, (Y.flow r).act t (B u) = B ((Y.flow r).act t u))
    (hc' : ∀ t u, (Y.flow r).act t (B' u) = B' ((Y.flow r).act t u))
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (hM : 0 ≤ M) :
    SmallRegularizer Y Z {r} (smallFactorConstant k Λ M) (((Y.flow r).average k τ).comp B)
      (((Y.flow r).average k τ).comp B') := by
  let A := (Y.flow r).average k τ
  have hm := hB.average_mul k hr hc hc' hΛ hΛ₀ hM
  have hC := zero_le_one.trans k.one_le_radialCommutatorConstant
  have hC' := k.radialDerivativeMass_nonneg
  have hle : 4 * (3 + 4 * Λ) * M ≤ smallFactorConstant k Λ M :=
    mul_le_mul_of_nonneg_right (by linarith) hM
  refine ⟨hm.norm_le.trans hle, hm.norm_adj_le.trans hle, hm.adj, hm.deriv, fun S P hS i =>
    (hm.comm hS i).mono (mul_le_mul_of_nonneg_right hle ((norm_nonneg _).trans hS.norm_le)), ?_⟩
  rintro S P hS _ rfl u u' hu
  have hP : 0 ≤ P := (norm_nonneg _).trans hS.norm_le
  rcases eq_or_ne τ 0 with hτ | hτ
  · have h₀ := hm.width hS
    rw [show |τ| = 0 by rw [hτ, abs_zero], mul_zero] at h₀
    have h₁ := ContinuousLinearMap.le_of_opNorm_le _ h₀ u'
    rw [zero_mul] at h₁
    exact h₁.trans (by unfold smallFactorConstant; positivity)
  · obtain ⟨v, hv, hvn⟩ := hB.comm hS _ hu
    let T := B'.comp S - S.comp B
    have hd := hB.deriv _ _ _ hu
    rw [hr.deriv_eq] at hv hd
    have h₁ : ‖A v‖ ≤ k.radialDerivativeMass * (M * P * ‖u‖) := by
      refine (norm_average_deriv_le k hτ hv).trans ?_
      have h₂ := T.le_of_opNorm_le (hB.width hS) u
      have h₃ : 0 < |τ| := abs_pos.2 hτ
      calc
        _ ≤ |τ|⁻¹ * k.radialDerivativeMass * (M * P * |τ| * ‖u‖) :=
          mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = (|τ|⁻¹ * |τ|) * (k.radialDerivativeMass * (M * P * ‖u‖)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ h₃.ne', one_mul]
    have h₂ : ‖A (v - T u')‖ ≤ M * P * ‖u‖ :=
      ((Y.flow _).norm_average_apply_le k τ _).trans hvn
    have h₃ : ‖A (S (B u')) - S (A (B u'))‖ ≤ k.radialCommutatorConstant * P * (M * ‖u‖) :=
      (smallGain_average k (hS.lip _) hτ hd).trans
        (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB.norm_le u) (by positivity))
    have he : ((A.comp B').comp S - S.comp (A.comp B)) u' =
        A v - A (v - T u') + (A (S (B u')) - S (A (B u'))) := by
      change A (B' (S u')) - S (A (B u')) = A v - A (v - (B' (S u') - S (B u'))) + _
      simp only [map_sub]
      abel
    change ‖((A.comp B').comp S - S.comp (A.comp B)) u'‖ ≤ _
    rw [he]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
      h₃)).trans ?_
    unfold smallFactorConstant
    have h₄ : 0 ≤ 4 * (3 + 4 * Λ) * (M * P * ‖u‖) := by positivity
    linarith only [h₄]

/-- Section 5.4, (5.36): the product of the averages along two central flows `r` and `o` and of a
further factor `B` of the same width is an average for the test derivatives `Y_r` and `Y_o`,
uniformly in the width. -/
theorem SmallRegularFactor.regularizer_two_flows {r o : ι} (hr : Y.Central r) (ho : Y.Central o)
    (hB : SmallRegularFactor Y Z τ M B B')
    (hc : ∀ i ∈ ({r, o} : Set ι), ∀ t u, (Y.flow i).act t (B u) = B ((Y.flow i).act t u))
    (hc' : ∀ i ∈ ({r, o} : Set ι), ∀ t u, (Y.flow i).act t (B' u) = B' ((Y.flow i).act t u))
    (hΛ : ∀ i, ‖Y.weight i‖ ≤ Λ) (hΛ₀ : 0 ≤ Λ) (hM : 0 ≤ M) :
    SmallRegularizer Y Z {r, o} (smallFactorConstant k Λ (4 * (3 + 4 * Λ) * M))
      (((Y.flow r).average k τ).comp (((Y.flow o).average k τ).comp B))
      (((Y.flow r).average k τ).comp (((Y.flow o).average k τ).comp B')) := by
  have hrm : r ∈ ({r, o} : Set ι) := Set.mem_insert _ _
  have hom : o ∈ ({r, o} : Set ι) := Set.mem_insert_of_mem _ rfl
  have hM' : 0 ≤ 4 * (3 + 4 * Λ) * M := by positivity
  have hro (u : H) : (Y.flow r).average k τ ((Y.flow o).average k τ u) =
      (Y.flow o).average k τ ((Y.flow r).average k τ u) :=
    average_apply_comm k ((smallFactor_average k ho τ).comm_flow r) τ u
  have hcomm {i j : ι} (hj : Y.Central j) {E : H →L[ℝ] H}
      (hE : ∀ t u, (Y.flow i).act t (E u) = E ((Y.flow i).act t u)) (t : ℝ) (u : H) :
      (Y.flow i).act t (((Y.flow j).average k τ).comp E u) =
        ((Y.flow j).average k τ).comp E ((Y.flow i).act t u) := by
    change (Y.flow i).act t ((Y.flow j).average k τ (E u)) = (Y.flow j).average k τ (E _)
    rw [(smallFactor_average k hj τ).comm_flow, hE]
  have h₁ := (hB.average_mul k ho (hc o hom) (hc' o hom) hΛ hΛ₀ hM).regularizer k hr
    (hcomm ho (hc r hrm)) (hcomm ho (hc' r hrm)) hΛ hΛ₀ hM'
  have h₂ := (hB.average_mul k hr (hc r hrm) (hc' r hrm) hΛ hΛ₀ hM).regularizer k ho
    (hcomm hr (hc o hom)) (hcomm hr (hc' o hom)) hΛ hΛ₀ hM'
  have he (E : H →L[ℝ] H) : ((Y.flow o).average k τ).comp (((Y.flow r).average k τ).comp E) =
      ((Y.flow r).average k τ).comp (((Y.flow o).average k τ).comp E) := by
    ext1 u
    exact (hro (E u)).symm
  rw [he, he] at h₂
  refine ⟨h₁.norm_le, h₁.norm_adj_le, h₁.adj, h₁.deriv, h₁.comm, ?_⟩
  rintro S P hS l (rfl | rfl)
  · exact h₁.gain hS _ rfl
  · exact h₂.gain hS _ rfl

end NLW
