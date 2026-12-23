module

public import NLW.Radial.PrincipalSmallAverage

import all NLW.Acoustic.AcousticMultiplierAveraging
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Products of averages of one width

Section 5.4, (5.36) and (5.38), and Lemma B.1. A factor of width `τ` is a symmetric contraction
commuting with the derivatives, whose commutator with a Lipschitz operator costs `τ`. The average
along a central flow (`SmallFrame.Central`) is a factor, and products of commuting factors are
factors. The product of the averages along two central flows `r` and `o` and of a further factor is
an average for the test derivatives `Y_r` and `Y_o`, with a constant independent of `τ`. The factor
`A` in `smallAverage_mul_factor` can contain the averages in the remaining variables.

The proof obtains the gain of the second derivative `Y_o` by including the averaging
factor along `o`.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Y : SmallFrame ι H}
  {τ M : ℝ} {A : H →L[ℝ] H}

/-- A factor of width `τ`: a symmetric contraction commuting with the flows and
the density, whose commutator with a Lipschitz operator of constant `β` is at most
`M β |τ|`. -/
structure SmallFactor (Y : SmallFrame ι H) (τ M : ℝ) (A : H →L[ℝ] H) : Prop where
  /-- The factor is a contraction. -/
  norm_le : ‖A‖ ≤ 1
  /-- The factor is symmetric. -/
  symm : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
  /-- The factor commutes with the flows. -/
  comm_flow : ∀ i t u, (Y.flow i).act t (A u) = A ((Y.flow i).act t u)
  /-- The factor commutes with the logarithmic derivatives of the density. -/
  comm_weight : ∀ i u, A (Y.weight i u) = Y.weight i (A u)
  /-- The commutator with a Lipschitz operator costs the width. -/
  comm : ∀ ⦃B : H →L[ℝ] H⦄ ⦃β : ℝ⦄, 0 ≤ β → (∀ i, SmallLip (Y.flow i) B β) →
    ∀ u, ‖A (B u) - B (A u)‖ ≤ M * β * |τ| * ‖u‖

/-- The flow with index `r` commutes with all the flows and the density, and its derivative needs no
correction. This holds for `∂ₓ` and `∂_Ω`. -/
structure SmallFrame.Central (Y : SmallFrame ι H) (r : ι) : Prop where
  /-- The density does not depend on the variable of the flow. -/
  weight_eq_zero : Y.weight r = 0
  /-- The flow commutes with the other flows. -/
  comm_flow : ∀ i s t u,
    (Y.flow r).act s ((Y.flow i).act t u) = (Y.flow i).act t ((Y.flow r).act s u)
  /-- The flow commutes with the logarithmic derivatives of the density. -/
  comm_weight : ∀ i s u, (Y.flow r).act s (Y.weight i u) = Y.weight i ((Y.flow r).act s u)

/-- The identity is a factor. -/
theorem smallFactor_id (Y : SmallFrame ι H) (τ : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    SmallFactor Y τ M (ContinuousLinearMap.id ℝ H) where
  norm_le := ContinuousLinearMap.norm_id_le
  symm _ _ := rfl
  comm_flow _ _ _ := rfl
  comm_weight _ _ := rfl
  comm B β hβ _ u := by
    simp only [ContinuousLinearMap.id_apply, sub_self, norm_zero]
    positivity

private theorem SmallFactor.norm_apply_le (hA : SmallFactor Y τ M A) (u : H) : ‖A u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using A.le_of_opNorm_le hA.norm_le u

/-- The product of two commuting factors of the same width. -/
theorem SmallFactor.mul {M' : ℝ} {A' : H →L[ℝ] H} (hA : SmallFactor Y τ M A)
    (hA' : SmallFactor Y τ M' A') (h : ∀ u, A (A' u) = A' (A u)) (hM : 0 ≤ M) :
    SmallFactor Y τ (M + M') (A.comp A') where
  norm_le := (A.opNorm_comp_le A').trans
    ((mul_le_mul hA.norm_le hA'.norm_le (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  symm x y := by
    change ⟪A (A' x), y⟫_ℝ = ⟪x, A (A' y)⟫_ℝ
    rw [hA.symm, hA'.symm, h]
  comm_flow i t u := by
    change (Y.flow i).act t (A (A' u)) = A (A' ((Y.flow i).act t u))
    rw [hA.comm_flow, hA'.comm_flow]
  comm_weight i u := by
    change A (A' (Y.weight i u)) = Y.weight i (A (A' u))
    rw [hA'.comm_weight, hA.comm_weight]
  comm B β hβ hB u := by
    have h₁ := hA.comm hβ hB (A' u)
    have h₂ := (hA.norm_apply_le _).trans (hA'.comm hβ hB u)
    have h₃ : M * β * |τ| * ‖A' u‖ ≤ M * β * |τ| * ‖u‖ :=
      mul_le_mul_of_nonneg_left (hA'.norm_apply_le u) (by positivity)
    have he : A.comp A' (B u) - B (A.comp A' u) =
        A (A' (B u) - B (A' u)) + (A (B (A' u)) - B (A (A' u))) := by
      rw [map_sub, sub_add_sub_cancel]
      rfl
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add h₂ (h₁.trans h₃)).trans_eq (by ring))

variable [CompleteSpace H] (k : AcousticAverageProfile)

/-- The average of width zero is the identity. -/
theorem average_width_zero (T : AcousticTranslationFlow H) :
    T.average k 0 = ContinuousLinearMap.id ℝ H := by
  ext1 u
  rw [T.average_apply]
  simp only [zero_mul, T.act_zero, intervalIntegral.integral_smul_const]
  rw [AcousticAverageProfile.interval_mass, one_smul, ContinuousLinearMap.id_apply]

/-- The average along a central flow is a factor. -/
theorem smallFactor_average {r : ι} (hr : Y.Central r) (τ : ℝ) :
    SmallFactor Y τ 1 ((Y.flow r).average k τ) where
  norm_le := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]
    exact (Y.flow r).norm_average_apply_le k τ u
  symm := average_symm k (Y.flow r) τ
  comm_flow i t u :=
    (average_apply_comm k (A := ((Y.flow i).act t).toContinuousLinearMap)
      (fun s v => hr.comm_flow i s t v) τ u).symm
  comm_weight i u := average_apply_comm k (hr.comm_weight i) τ u
  comm B β hβ hB u := by
    rw [one_mul]
    exact norm_average_comm_le k (hB r) hβ τ u

omit [CompleteSpace H] in
/-- The derivative along a central flow is its generator. -/
theorem SmallFrame.Central.deriv_eq {r : ι} (hr : Y.Central r) :
    Y.deriv r = fun u u' => HasDerivAt (fun t => (Y.flow r).act t u) u' 0 := by
  funext u u'
  change HasDerivAt _ (u' + Y.weight r u) 0 = _
  rw [hr.weight_eq_zero, zero_apply, add_zero]

/-- Section 5.4, (5.36): the average along a central flow `r` times a factor of the same width gains
the derivative `Y_r`, uniformly in the width. -/
theorem smallAverage_mul_factor {r : ι} (hr : Y.Central r) (hA : SmallFactor Y τ M A)
    (hM : 0 ≤ M) : SmallAverage Y {r}
      (k.radialCommutatorConstant + k.radialDerivativeMass * M + 2)
      (((Y.flow r).average k τ).comp A) := by
  have hc (u : H) : (Y.flow r).average k τ (A u) = A ((Y.flow r).average k τ u) :=
    average_apply_comm k (hA.comm_flow r) τ u
  have h := (smallFactor_average k hr τ).mul hA hc zero_le_one
  refine ⟨h.norm_le, h.symm, h.comm_flow, h.comm_weight, ?_⟩
  rintro B β hβ hB _ rfl
  rw [hr.deriv_eq]
  have hC := zero_le_one.trans k.one_le_radialCommutatorConstant
  have hC' := k.radialDerivativeMass_nonneg
  rcases eq_or_ne τ 0 with hτ | hτ
  · intro u u' _
    have h₀ := h.comm hβ hB u'
    rw [hτ, abs_zero, mul_zero, zero_mul] at h₀
    exact (by simpa only [hτ] using h₀ : _ ≤ (0 : ℝ)).trans (by positivity)
  · exact smallGain_average_comp k hA.norm_le (hA.comm_flow _) (hB _) hβ hτ (hA.comm hβ hB)

/-- Section 5.4, (5.36): the product of the averages along two central flows `r` and `o` and of a
further factor `A` of the same width is an average for the test derivatives `Y_r` and `Y_o`,
uniformly in the width. -/
theorem smallAverage_two_flows {r o : ι} (hr : Y.Central r) (ho : Y.Central o)
    (hA : SmallFactor Y τ M A) (hM : 0 ≤ M) : SmallAverage Y {r, o}
      (k.radialCommutatorConstant + k.radialDerivativeMass * (1 + M) + 2)
      (((Y.flow r).average k τ).comp (((Y.flow o).average k τ).comp A)) := by
  have hroA (T : ι) (u : H) : (Y.flow T).average k τ (A u) = A ((Y.flow T).average k τ u) :=
    average_apply_comm k (hA.comm_flow T) τ u
  have hro (u : H) : (Y.flow r).average k τ ((Y.flow o).average k τ u) =
      (Y.flow o).average k τ ((Y.flow r).average k τ u) :=
    average_apply_comm k ((smallFactor_average k ho τ).comm_flow r) τ u
  have h₁ := smallAverage_mul_factor k hr
    ((smallFactor_average k ho τ).mul hA (hroA o) zero_le_one) (by positivity)
  have h₂ := smallAverage_mul_factor k ho
    ((smallFactor_average k hr τ).mul hA (hroA r) zero_le_one) (by positivity)
  have he : ((Y.flow o).average k τ).comp (((Y.flow r).average k τ).comp A) =
      ((Y.flow r).average k τ).comp (((Y.flow o).average k τ).comp A) := by
    ext1 u
    exact (hro (A u)).symm
  rw [he] at h₂
  refine ⟨h₁.norm_le, h₁.symm, h₁.comm_flow, h₁.comm_weight, ?_⟩
  rintro B β hβ hB l (rfl | rfl)
  · exact h₁.gain hβ hB _ rfl
  · exact h₂.gain hβ hB _ rfl

end NLW
