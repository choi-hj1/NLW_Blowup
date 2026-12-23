module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Integrals of periodic functions over a unit interval

The integral of a function of period one over a unit interval is invariant under translations. This
is used for the averages in the torus variables and for the local Sobolev bound in these variables
(Lemma B.1 and (5.43)).
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace NLW

theorem lintegral_unit_period (g : ℝ → ℝ≥0∞) (hg : ∀ r, g (r + 1) = g r) (s : ℝ) :
    ∫⁻ r in Icc (0 : ℝ) 1, g (r + s) = ∫⁻ r in Icc (0 : ℝ) 1, g r := by
  have h₁ : ∫⁻ r in Ioc (0 : ℝ) 1, g (r + s) = ∫⁻ r in Ioc s (s + 1), g r := by
    have hp := (measurePreserving_add_right (volume : Measure ℝ) s).setLIntegral_comp_emb
      (measurableEmbedding_addRight s) g (Ioc (0 : ℝ) 1)
    rw [hp, image_add_const_Ioc, zero_add, add_comm]
  have hper : Function.Periodic g 1 := hg
  have h₂ : ∫⁻ r in Ioc s (s + 1), g r = ∫⁻ r in Ioc (0 : ℝ) (0 + 1), g r := by
    have : VAddInvariantMeasure (AddSubgroup.zmultiples (1 : ℝ)) ℝ volume :=
      ⟨fun c s _ => measure_preimage_add _ _ _⟩
    exact (isAddFundamentalDomain_Ioc one_pos s).setLIntegral_eq
      (isAddFundamentalDomain_Ioc one_pos 0) g hper.map_vadd_zmultiples
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, h₁, h₂, zero_add, setLIntegral_congr Ioc_ae_eq_Icc]

/-- Lebesgue measure on the unit cell of the two torus variables. -/
@[expose] noncomputable def smallTorusMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))

instance smallProductPeriod_isProbabilityMeasure : IsProbabilityMeasure smallTorusMeasure := by
  have h : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  unfold smallTorusMeasure
  infer_instance

/-- The integral over the unit cell of a function periodic in both variables is
invariant under translations. -/
theorem lintegral_smallTorusMeasure_add {φ : ℝ × ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (h₁ : ∀ r s, φ (r + 1, s) = φ (r, s)) (h₂ : ∀ r s, φ (r, s + 1) = φ (r, s)) (v : ℝ × ℝ) :
    ∫⁻ θ, φ (θ + v) ∂smallTorusMeasure = ∫⁻ θ, φ θ ∂smallTorusMeasure := by
  have hm : Measurable fun θ => φ (θ + v) := hφ.comp (measurable_id.add_const v)
  rw [smallTorusMeasure, lintegral_prod _ hm.aemeasurable, lintegral_prod _ hφ.aemeasurable]
  have h (r : ℝ) : ∫⁻ s in Icc (0 : ℝ) 1, φ ((r, s) + v) =
      ∫⁻ s in Icc (0 : ℝ) 1, φ (r + v.1, s) :=
    lintegral_unit_period (fun s => φ (r + v.1, s)) (fun s => h₂ _ s) v.2
  simp only [h]
  exact lintegral_unit_period (fun r => ∫⁻ s in Icc (0 : ℝ) 1, φ (r, s))
    (fun r => lintegral_congr fun s => h₁ r s) v.1

end NLW
