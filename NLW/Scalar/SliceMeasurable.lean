module

public import NLW.Scalar.AbsoluteConvolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod

/-! # Measurability of spatial slices

Jointly measurable frequency profiles are closed under finite spatial convolution.
Their weighted spatial seminorms are measurable functions of the parameter.
-/

public section

namespace NLW

open MeasureTheory
open scoped ENNReal

variable {T : Type*} [MeasurableSpace T]

/-- Spatial convolution preserves joint measurability in the parameter and frequency. -/
theorem measurable_complexConvolution {f g : T → Space → ℂ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z : T × Space => complexConvolution (f z.1) (g z.1) z.2) := by
  have hleft : Measurable (fun z : (T × Space) × Space => (z.1.1, z.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  have hright : Measurable (fun z : (T × Space) × Space => (z.1.1, z.1.2 - z.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)
  exact ((hf.comp hleft).mul (hg.comp hright)).stronglyMeasurable.integral_prod_right'.measurable

/-- A left fold of spatial convolutions is jointly measurable. The index list can
enumerate a `Fin n` family in any order, with the initial profile supplied separately. -/
theorem measurable_foldl_complexConvolution {ι : Type*}
    (indices : List ι) {f : T → Space → ℂ} {g : ι → T → Space → ℂ}
    (hf : Measurable (Function.uncurry f))
    (hg : ∀ i ∈ indices, Measurable (Function.uncurry (g i))) :
    Measurable (fun z : T × Space =>
      ((indices.map (fun i => g i z.1)).foldl complexConvolution (f z.1)) z.2) := by
  induction indices generalizing f with
  | nil => exact hf
  | cons i indices ih =>
    exact ih (f := fun t => complexConvolution (f t) (g i t))
      (measurable_complexConvolution hf (hg i (List.mem_cons_self ..)))
      (fun j hj => hg j (List.mem_cons_of_mem _ hj))

variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- The extended spatial seminorm of a jointly measurable profile is measurable in
the parameter for every exponent, including the essential-supremum endpoint. -/
theorem measurable_eLpNorm_slice {f : T → Space → E}
    (hf : Measurable (Function.uncurry f)) (p : ℝ≥0∞) :
    Measurable (fun t => eLpNorm (f t) p volume) := by
  have hslice (t : T) : AEStronglyMeasurable (f t) volume :=
    (hf.comp measurable_prodMk_left).aestronglyMeasurable
  by_cases hp₀ : p = 0
  · subst p
    simpa only [eLpNorm, hslice, ite_true] using
      (measurable_const : Measurable (fun _ : T => (0 : ℝ≥0∞)))
  by_cases hp_top : p = ∞
  · subst p
    simp only [eLpNorm_exponent_top (hslice _), eLpNormEssSup_eq_essSup_eNorm]
    apply measurable_of_Iic
    intro c
    have hset : MeasurableSet {z : T × Space | c < ‖f z.1 z.2‖ₑ} :=
      measurableSet_lt measurable_const hf.eNorm
    have hmeasure : Measurable (fun t : T => volume {x : Space | c < ‖f t x‖ₑ}) :=
      measurable_measure_prodMk_left hset
    have hpreimage :
        (fun t => essSup (fun x => ‖f t x‖ₑ) volume) ⁻¹' Set.Iic c =
          (fun t : T => volume {x : Space | c < ‖f t x‖ₑ}) ⁻¹' {0} := by
      ext t
      change essSup (fun x => ‖f t x‖ₑ) volume ≤ c ↔
        volume {x : Space | c < ‖f t x‖ₑ} = 0
      rw [← show (∀ᵐ x ∂(volume : Measure Space), ‖f t x‖ₑ ≤ c) ↔
        volume {x : Space | c < ‖f t x‖ₑ} = 0 by simp only [ae_iff, not_le]]
      exact ⟨fun h => (ENNReal.ae_le_essSup _).mono (fun _ hx => hx.trans h),
        essSup_le_of_ae_le c⟩
    rw [hpreimage]
    exact hmeasure (measurableSet_singleton 0)
  · simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top (hslice _)]
    have hintegrand : Measurable (fun z : T × Space => ‖f z.1 z.2‖ₑ ^ p.toReal) :=
      ENNReal.continuous_rpow_const.measurable.comp hf.eNorm
    exact ENNReal.continuous_rpow_const.measurable.comp hintegrand.lintegral_prod_right'

/-- The real-valued spatial seminorm is measurable in the parameter. -/
theorem measurable_lpNorm_slice {f : T → Space → E}
    (hf : Measurable (Function.uncurry f)) (p : ℝ≥0∞) :
    Measurable (fun t => lpNorm (f t) p volume) :=
  (measurable_eLpNorm_slice hf p).ennreal_toReal

/-- Multiplication by a jointly measurable real weight gives a measurable spatial
seminorm, with no finiteness requirement on the seminorm of any slice. -/
theorem measurable_weighted_lpNorm_slice [NormedSpace ℝ E]
    {w : T → Space → ℝ} {f : T → Space → E}
    (hw : Measurable (Function.uncurry w)) (hf : Measurable (Function.uncurry f))
    (p : ℝ≥0∞) :
    Measurable (fun t => lpNorm (fun x => w t x • f t x) p volume) :=
  measurable_lpNorm_slice (hw.smul hf) p

end NLW
