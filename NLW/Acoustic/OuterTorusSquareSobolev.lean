module

public import NLW.Radial.OuterAverage
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import NLW.Angular.RoundDiskSobolev

/-! # Pointwise square Sobolev estimate on the outer phase torus -/

public section

open MeasureTheory Set

namespace NLW

/-- A pointwise value on the outer phase torus is bounded by the sum of the
four Haar square norms of the function, its two coordinate derivatives, and
the first coordinate derivative of the second. The derivative hypotheses use
the period-one lifts to real coordinates. -/
theorem norm_le_outer_torus_square_sobolev
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f f₁ f₂ f₁₂ : OuterTorus → F}
    (hf : Continuous f) (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (h₁₂ : Continuous f₁₂)
    (hd₁ : ∀ s t : ℝ, HasDerivAt (fun u : ℝ => f (↑u, ↑t)) (f₁ (↑s, ↑t)) s)
    (hd₂ : ∀ s t : ℝ, HasDerivAt (fun u : ℝ => f (↑s, ↑u)) (f₂ (↑s, ↑t)) t)
    (hd₁₂ : ∀ s t : ℝ, HasDerivAt (fun u : ℝ => f₂ (↑u, ↑t)) (f₁₂ (↑s, ↑t)) s)
    (x : OuterTorus) :
    ‖f x‖ ≤ lpNorm f 2 outerTorusMeasure + lpNorm f₁ 2 outerTorusMeasure +
      lpNorm f₂ 2 outerTorusMeasure + lpNorm f₁₂ 2 outerTorusMeasure := by
  let q : ℝ × ℝ → OuterTorus := fun z => (↑z.1, ↑z.2)
  have hq : Continuous q :=
    ((AddCircle.continuous_mk' 1).comp continuous_fst).prodMk
      ((AddCircle.continuous_mk' 1).comp continuous_snd)
  have hcircle : MeasurePreserving ((↑) : ℝ → UnitAddCircle)
      (volume.restrict (Ioc 0 1)) volume := by
    simpa only [zero_add] using UnitAddCircle.measurePreserving_mk 0
  have hrestrict : (volume : Measure ℝ).restrict (Ioc 0 1) = volume.restrict (Icc 0 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hqμ : MeasurePreserving q
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) outerTorusMeasure := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← hrestrict]
    exact hcircle.prod hcircle
  have hnorm {g : OuterTorus → F} (hg : Continuous g) :
      localSquareNorm volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (g ∘ q) =
        lpNorm g 2 outerTorusMeasure := by
    rw [localSquareNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
      ENNReal.ofNat_ne_top hg.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
    rw [← hqμ.map_eq]
    exact congrArg Real.sqrt (integral_map_of_stronglyMeasurable
      (f := fun y => ‖g y‖ ^ (2 : ℕ)) hqμ.measurable
      (hg.norm.pow 2).stronglyMeasurable).symm
  let s := AddCircle.equivIoc (1 : ℝ) 0 x.1
  let t := AddCircle.equivIoc (1 : ℝ) 0 x.2
  have hs : (s : ℝ) ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa only [zero_add] using s.2)
  have ht : (t : ℝ) ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self (by simpa only [zero_add] using t.2)
  have hx : q (s, t) = x := by
    simp only [q, s, t, AddCircle.coe_equivIoc, Prod.eta]
  have h := norm_le_square_sobolev (by norm_num : (0 : ℝ) < 1) hs ht
    (hf.comp hq).continuousOn (h₁.comp hq).continuousOn (h₂.comp hq).continuousOn
    (h₁₂.comp hq).continuousOn (fun z _ => hd₁ z.1 z.2) (fun z _ => hd₂ z.1 z.2)
    (fun z _ => hd₁₂ z.1 z.2)
  simpa only [Function.comp_apply, hx, sub_zero, inv_one, one_mul,
    hnorm hf, hnorm h₁, hnorm h₂, hnorm h₁₂] using h

end NLW
