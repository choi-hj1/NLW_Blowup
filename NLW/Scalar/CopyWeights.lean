module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Weights for a sum of two measures

The two summands have complementary real Radon–Nikodym weights. These weights give the integral
identities and transfer almost-everywhere conditions in Section 7.8.
-/

public section

open Filter MeasureTheory

namespace NLW

variable {X : Type*} [MeasurableSpace X]

/-- The first-copy weight, clipped at one to give a pointwise bound. -/
@[expose] noncomputable def copyWeight (ν₁ ν₂ : Measure X) (x : X) : ℝ :=
  min (ν₁.rnDeriv (ν₁ + ν₂) x).toReal 1

/-- The copy weight is measurable. -/
theorem measurable_copyWeight (ν₁ ν₂ : Measure X) : Measurable (copyWeight ν₁ ν₂) :=
  ((Measure.measurable_rnDeriv ν₁ (ν₁ + ν₂)).ennreal_toReal).min measurable_const

/-- The copy weight is nonnegative and at most one at every point. -/
theorem copyWeight_mem_Icc (ν₁ ν₂ : Measure X) (x : X) :
    copyWeight ν₁ ν₂ x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min ENNReal.toReal_nonneg zero_le_one, min_le_right _ _⟩

variable (ν₁ ν₂ : Measure X) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]

private theorem copyWeight_eq_rnDeriv :
    ∀ᵐ x ∂(ν₁ + ν₂),
      copyWeight ν₁ ν₂ x = (ν₁.rnDeriv (ν₁ + ν₂) x).toReal ∧
      1 - copyWeight ν₁ ν₂ x = (ν₂.rnDeriv (ν₁ + ν₂) x).toReal := by
  filter_upwards [(ν₁ + ν₂).rnDeriv_self, Measure.rnDeriv_add' ν₁ ν₂ (ν₁ + ν₂),
    ν₁.rnDeriv_ne_top (ν₁ + ν₂), ν₂.rnDeriv_ne_top (ν₁ + ν₂)] with x hself hadd h₁ h₂
  have hsum : ν₁.rnDeriv (ν₁ + ν₂) x + ν₂.rnDeriv (ν₁ + ν₂) x = 1 :=
    hadd.symm.trans hself
  have hreal : (ν₁.rnDeriv (ν₁ + ν₂) x).toReal + (ν₂.rnDeriv (ν₁ + ν₂) x).toReal = 1 := by
    rw [← ENNReal.toReal_add h₁ h₂, hsum, ENNReal.toReal_one]
  have hle : (ν₁.rnDeriv (ν₁ + ν₂) x).toReal ≤ 1 := by
    rw [← hreal]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hw : copyWeight ν₁ ν₂ x = (ν₁.rnDeriv (ν₁ + ν₂) x).toReal := min_eq_left hle
  exact ⟨hw, sub_eq_of_eq_add (by rw [hw, add_comm, hreal])⟩

private theorem withDensity_eq_of_ae_eq_toReal_rnDeriv {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {w : X → ℝ} (hμν : μ ≤ ν)
    (hw : ∀ᵐ x ∂ν, w x = (μ.rnDeriv ν x).toReal) :
    ν.withDensity (fun x ↦ ENNReal.ofReal (w x)) = μ := by
  have hsing := Measure.singularPart_eq_zero_of_ac hμν.absolutelyContinuous
  have hdecomp := μ.singularPart_add_rnDeriv ν
  rw [hsing, zero_add] at hdecomp
  refine (withDensity_congr_ae ?_).trans hdecomp
  filter_upwards [hw, μ.rnDeriv_ne_top ν] with x hx htop
  exact (congrArg ENNReal.ofReal hx).trans (ENNReal.ofReal_toReal htop)

/-- Weighting the sum by the copy weight recovers the first measure. -/
theorem withDensity_copyWeight :
    (ν₁ + ν₂).withDensity (fun x ↦ ENNReal.ofReal (copyWeight ν₁ ν₂ x)) = ν₁ :=
  withDensity_eq_of_ae_eq_toReal_rnDeriv (Measure.le_add_right le_rfl)
    ((copyWeight_eq_rnDeriv ν₁ ν₂).mono fun _ hx ↦ hx.1)

/-- Weighting the sum by the complementary weight recovers the second measure. -/
theorem withDensity_one_sub_copyWeight :
    (ν₁ + ν₂).withDensity (fun x ↦ ENNReal.ofReal (1 - copyWeight ν₁ ν₂ x)) = ν₂ :=
  withDensity_eq_of_ae_eq_toReal_rnDeriv (Measure.le_add_left le_rfl)
    ((copyWeight_eq_rnDeriv ν₁ ν₂).mono fun _ hx ↦ hx.2)

private theorem integrable_mul_and_integral_eq_of_withDensity {μ ν : Measure X}
    {w f : X → ℝ} (hw : Measurable w) (h0 : ∀ x, 0 ≤ w x)
    (hν : μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) = ν) :
    (Integrable (fun x ↦ w x * f x) μ ↔ Integrable f ν) ∧
      (∫ x, f x ∂ν) = ∫ x, w x * f x ∂μ := by
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hR : ∀ x, (ENNReal.ofReal (w x)).toReal = w x := fun x ↦ ENNReal.toReal_ofReal (h0 x)
  have hint := integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal htop (g := f)
  have heq := integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal htop f
  simp only [hν, hR, smul_eq_mul] at hint heq
  exact ⟨hint.symm, heq⟩

/-- The first weighted integrand is integrable exactly when the original is integrable
for the first measure, and their integrals agree. -/
theorem copyWeight_integrable_integral (f : X → ℝ) :
    (Integrable (fun x ↦ copyWeight ν₁ ν₂ x * f x) (ν₁ + ν₂) ↔ Integrable f ν₁) ∧
      (∫ x, f x ∂ν₁) = ∫ x, copyWeight ν₁ ν₂ x * f x ∂(ν₁ + ν₂) :=
  integrable_mul_and_integral_eq_of_withDensity (measurable_copyWeight ν₁ ν₂)
    (fun x ↦ (copyWeight_mem_Icc ν₁ ν₂ x).1) (withDensity_copyWeight ν₁ ν₂)

/-- The complementary weighted integrand is integrable exactly when the original is
integrable for the second measure, and their integrals agree. -/
theorem one_sub_copyWeight_integrable_integral (f : X → ℝ) :
    (Integrable (fun x ↦ (1 - copyWeight ν₁ ν₂ x) * f x) (ν₁ + ν₂) ↔ Integrable f ν₂) ∧
      (∫ x, f x ∂ν₂) = ∫ x, (1 - copyWeight ν₁ ν₂ x) * f x ∂(ν₁ + ν₂) :=
  integrable_mul_and_integral_eq_of_withDensity (measurable_const.sub (measurable_copyWeight ν₁ ν₂))
    (fun x ↦ sub_nonneg.mpr (copyWeight_mem_Icc ν₁ ν₂ x).2) (withDensity_one_sub_copyWeight ν₁ ν₂)

private theorem ae_iff_of_withDensity {μ ν : Measure X} {w : X → ℝ} {P : X → Prop}
    (hw : Measurable w) (hν : μ.withDensity (fun x ↦ ENNReal.ofReal (w x)) = ν) :
    (∀ᵐ x ∂ν, P x) ↔ ∀ᵐ x ∂μ, 0 < w x → P x := by
  rw [← hν, ae_withDensity_iff hw.ennreal_ofReal]
  simp only [← pos_iff_ne_zero, ENNReal.ofReal_pos]

/-- A first-copy condition holds almost everywhere for the sum where its weight is positive
exactly when it holds almost everywhere for the first measure. -/
theorem ae_copyWeight_pos_iff {P : X → Prop} :
    (∀ᵐ x ∂ν₁, P x) ↔ ∀ᵐ x ∂(ν₁ + ν₂), 0 < copyWeight ν₁ ν₂ x → P x :=
  ae_iff_of_withDensity (measurable_copyWeight ν₁ ν₂) (withDensity_copyWeight ν₁ ν₂)

/-- A second-copy condition holds almost everywhere for the sum where its complementary
weight is positive exactly when it holds almost everywhere for the second measure. -/
theorem ae_one_sub_copyWeight_pos_iff {P : X → Prop} :
    (∀ᵐ x ∂ν₂, P x) ↔ ∀ᵐ x ∂(ν₁ + ν₂), 0 < 1 - copyWeight ν₁ ν₂ x → P x :=
  ae_iff_of_withDensity (measurable_const.sub (measurable_copyWeight ν₁ ν₂))
    (withDensity_one_sub_copyWeight ν₁ ν₂)

end NLW
