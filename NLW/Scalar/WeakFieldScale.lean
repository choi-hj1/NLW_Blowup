module

public import NLW.Scalar.FieldIntegrability
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import NLW.Scalar.FieldControl
import NLW.Scalar.WeakTimePrimitive
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Weak time differentiation of the scaled Fourier field -/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal ContDiff

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integrable_smul_of_test_support {u : ℝ → E} {g : ℝ → ℝ} {t : ℝ}
    (hu : LocallyIntegrableOn u (Ioi t)) (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgs : tsupport g ⊆ Ioi t) : Integrable (fun a => g a • u a) := by
  have hi := (hu.integrableOn_compact_subset hgs hgc).continuousOn_smul hg.continuousOn hgc
  exact hi.integrable_of_forall_notMem_eq_zero fun a ha =>
    by rw [image_eq_zero_of_notMem_tsupport ha, zero_smul]

/-- A smooth time multiplier obeys the product rule for the Bochner weak derivative
on an open right half-line. -/
theorem weak_time_deriv_smul_Ioi {A : ℝ → ℝ} {u v : ℝ → E} {t : ℝ}
    (hA : ContDiff ℝ ∞ A) (hu : LocallyIntegrableOn u (Ioi t))
    (hv : LocallyIntegrableOn v (Ioi t))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • u a) = -(∫ a, φ a • v a)) :
    LocallyIntegrableOn (fun a => A a • u a) (Ioi t) ∧
    LocallyIntegrableOn (fun a => A a • v a + deriv A a • u a) (Ioi t) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • (A a • u a)) =
        -(∫ a, φ a • (A a • v a + deriv A a • u a)) := by
  have hAd := (contDiff_infty_iff_deriv.mp hA).2.continuous
  have hAu := hu.continuousOn_smul isOpen_Ioi.isLocallyClosed hA.continuous.continuousOn
  have hAv := hv.continuousOn_smul isOpen_Ioi.isLocallyClosed hA.continuous.continuousOn
  have hAdu := hu.continuousOn_smul isOpen_Ioi.isLocallyClosed hAd.continuousOn
  refine ⟨hAu, hAv.add hAdu, ?_⟩
  intro φ hφ hφc hφs
  have hdφ := (contDiff_infty_iff_deriv.mp hφ).2.continuous
  have h₁ := integrable_smul_of_test_support hAu hdφ hφc.deriv
    (tsupport_deriv_subset.trans hφs)
  have h₂ := integrable_smul_of_test_support hAdu hφ.continuous hφc hφs
  have h₃ := integrable_smul_of_test_support hAv hφ.continuous hφc hφs
  have htest := hweak (φ * A) (hφ.mul hA) hφc.mul_right
    (tsupport_mul_subset_left.trans hφs)
  have hprod (a : ℝ) :
      deriv (φ * A) a • u a = deriv φ a • (A a • u a) + φ a • (deriv A a • u a) := by
    rw [deriv_mul (hφ.differentiable (by simp) a) (hA.differentiable (by simp) a),
      add_smul, mul_smul, mul_smul]
  simp_rw [hprod, Pi.mul_apply, mul_smul] at htest
  rw [integral_add h₁ h₂] at htest
  simp_rw [smul_add]
  rw [integral_add h₃ h₂, neg_add]
  exact (eq_sub_of_add_eq htest).trans (sub_eq_add_neg _ _)

/-- The time factor in Section 9.4 gives the weak derivative of the scaled field with the 80δ
product-rule term. -/
theorem weak_time_deriv_fieldTimeWeight_Ioi {u v : ℝ → E} {h δ t : ℝ}
    (hu : LocallyIntegrableOn u (Ioi t)) (hv : LocallyIntegrableOn v (Ioi t))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • u a) = -(∫ a, φ a • v a)) :
    let A := fieldTimeWeight h δ
    let F := fun a => A a • u a
    let G := fun a => A a • (v a + (80 * δ) • u a)
    LocallyIntegrableOn F (Ioi t) ∧ LocallyIntegrableOn G (Ioi t) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
        (∫ a, deriv φ a • F a) = -(∫ a, φ a • G a) := by
  have hA : ContDiff ℝ ∞ (fieldTimeWeight h δ) := by
    unfold fieldTimeWeight
    fun_prop
  have hprod (a : ℝ) :
      fieldTimeWeight h δ a • v a + deriv (fieldTimeWeight h δ) a • u a =
        fieldTimeWeight h δ a • (v a + (80 * δ) • u a) := by
    have hderiv : HasDerivAt (fieldTimeWeight h δ)
        ((80 * δ) * fieldTimeWeight h δ a) a := hasDerivAt_fieldControl_scale h δ a
    rw [hderiv.deriv, smul_add,
      smul_smul, mul_comm (fieldTimeWeight h δ a)]
  simpa only [hprod] using weak_time_deriv_smul_Ioi hA hu hv hweak

end Bochner

/-- The scaled spatial L² field has an open-half-line primitive. When the inputs
are Fourier profiles of the field and its weak time derivative, the primitive and
its derivative have the respective scaled order-three Fourier representatives for
almost every time and almost every frequency. -/
theorem exists_spatial_fieldTimeWeight_primitive_Ioi
    {h δ t : ℝ} {qHat qHat' : ℝ → Space → ℂ}
    {Q Q' : ℝ → Lp ℂ 2 (volume : Measure Space)}
    (hQ : LocallyIntegrableOn Q (Ioi t)) (hQ' : LocallyIntegrableOn Q' (Ioi t))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • Q a) = -(∫ a, φ a • Q' a))
    (hrep : ∀ᵐ a ∂volume.restrict (Ioi t),
      Q a =ᵐ[volume] fun x => fourierSobolevWeight x • qHat a x)
    (hrep' : ∀ᵐ a ∂volume.restrict (Ioi t),
      Q' a =ᵐ[volume] fun x => fourierSobolevWeight x • qHat' a x) :
    let A := fieldTimeWeight h δ
    let μ := volume.restrict (Ioi t)
    ∃ F G : ℝ → Lp ℂ 2 (volume : Measure Space),
      AEStronglyMeasurable G μ ∧
      (∀ᵐ a ∂μ, F a =ᵐ[volume] fun x => (A a * fourierSobolevWeight x) • qHat a x) ∧
      (∀ᵐ a ∂μ, G a =ᵐ[volume] fun x =>
        (A a * fourierSobolevWeight x) • (qHat' a x + (80 * δ) • qHat a x)) ∧
      (∀ s a, t < s → s ≤ a → F a - F s = ∫ r in s..a, G r) := by
  intro A μ
  let G := fun a => A a • (Q' a + (80 * δ) • Q a)
  obtain ⟨hF, hG, hw⟩ := weak_time_deriv_fieldTimeWeight_Ioi (h := h) (δ := δ) hQ hQ' hweak
  obtain ⟨F, hFrep, hinc, _, _⟩ := exists_time_primitive_of_weak_deriv_Ioi hF hG hw
  refine ⟨F, G, hG.aestronglyMeasurable, ?_, ?_, fun s a hs hsa => hinc s a hs (hs.trans_le hsa)⟩
  · filter_upwards [hFrep, hrep] with a ha hqa
    rw [ha]
    filter_upwards [Lp.coeFn_smul (A a) (Q a), hqa] with x hx hqx
    simpa only [Pi.smul_apply, hqx, smul_smul] using hx
  · filter_upwards [hrep, hrep'] with a ha ha'
    filter_upwards [Lp.coeFn_smul (A a) (Q' a + (80 * δ) • Q a),
      Lp.coeFn_add (Q' a) ((80 * δ) • Q a), Lp.coeFn_smul (80 * δ) (Q a), ha, ha']
      with x hx hadd hsmul hqx hq'x
    change (A a • (Q' a + (80 * δ) • Q a)) x =
      (A a * fourierSobolevWeight x) • (qHat' a x + (80 * δ) • qHat a x)
    rw [hx, Pi.smul_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply, hqx, hq'x,
      smul_comm (80 * δ) (fourierSobolevWeight x), ← smul_add, smul_smul]

end NLW
