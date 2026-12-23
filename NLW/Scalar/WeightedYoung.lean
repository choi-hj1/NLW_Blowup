module

public import NLW.Scalar.WeightedBinary
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import NLW.Scalar.YoungTwo
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.NormNum

/-! # The weighted binary Young inequality on Euclidean space

A maximum bound for the output weight reduces the weighted `L²` estimate
to two applications of Young's inequality.
-/

public section

namespace NLW

open MeasureTheory

/-- The real convolution of measurable functions is measurable. -/
theorem measurable_realConvolution {f g : Space → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (realConvolution f g) := by
  have h : Measurable (fun p : Space × Space => f p.2 * g (p.1 - p.2)) :=
    (hf.comp measurable_snd).mul (hg.comp (measurable_fst.sub measurable_snd))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

private theorem realConvolution_congr_ae {f f' g g' : Space → ℝ}
    (hf : f =ᵐ[volume] f') (hg : g =ᵐ[volume] g') :
    realConvolution f g = realConvolution f' g' := by
  funext x
  apply integral_congr_ae
  exact hf.mul ((volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp hg)

private theorem exists_measurable_nonneg_ae_eq {f : Space → ℝ}
    (hf : AEStronglyMeasurable f volume) (h₀ : ∀ᵐ x : Space, 0 ≤ f x) :
    ∃ f' : Space → ℝ, Measurable f' ∧ (∀ x, 0 ≤ f' x) ∧ f =ᵐ[volume] f' := by
  refine ⟨fun x => |hf.mk f x|, continuous_abs.measurable.comp hf.measurable_mk,
    fun x => abs_nonneg _, ?_⟩
  filter_upwards [hf.ae_eq_mk, h₀] with x hx hx₀
  rw [← hx, abs_of_nonneg hx₀]

private theorem weighted_young_convolution_two_of_measurable {f g A B C : Space → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hfm : Measurable f) (hgm : Measurable g)
    (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hC : ∀ x, 0 ≤ C x)
    (hmax : ∀ x y, A (x + y) ≤ max (B x) (C y))
    (hfB : MemLp (fun x => B x * f x) 2 volume)
    (hgC : MemLp (fun x => C x * g x) 2 volume) :
    MemLp (fun x => A x * realConvolution f g x) 2 volume ∧
      lpNorm (fun x => A x * realConvolution f g x) 2 volume ≤
        lpNorm (fun x => B x * f x) 2 volume * (∫ x, g x) +
          (∫ x, f x) * lpNorm (fun x => C x * g x) 2 volume := by
  obtain ⟨hleft_swap, hleft, hleft_norm⟩ :=
    young_convolution_two hg hfB hgm (hBm.mul hfm) hg₀
  obtain ⟨hright, hright_mem, hright_norm⟩ :=
    young_convolution_two hf hgC hfm (hCm.mul hgm) hf₀
  change MemLp (realConvolution g (fun y => B y * f y)) 2 volume at hleft
  change lpNorm (realConvolution g (fun y => B y * f y)) 2 volume ≤ _ at hleft_norm
  rw [realConvolution_comm g (fun y => B y * f y)] at hleft hleft_norm
  have hleft_int : ∀ᵐ x : Space, Integrable (fun y => (B y * f y) * g (x - y)) := by
    filter_upwards [hleft_swap] with x hx
    have hshift := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hx
    change Integrable (fun y => g (x - y) * (B (x - (x - y)) * f (x - (x - y)))) at hshift
    simpa only [sub_sub_cancel, mul_comm] using hshift
  change MemLp (realConvolution f (fun y => C y * g y)) 2 volume at hright_mem
  change lpNorm (realConvolution f (fun y => C y * g y)) 2 volume ≤ _ at hright_norm
  have hbound := weight_mul_realConvolution_le hf hg (.of_forall hf₀) (.of_forall hg₀)
    hAm hBm hCm hA hB hC hmax hleft_int hright
  have hdom : ∀ᵐ x : Space, ‖A x * realConvolution f g x‖ ≤
      (realConvolution (fun y => B y * f y) g +
        realConvolution f (fun y => C y * g y)) x := by
    filter_upwards [hbound] with x hx
    rw [Real.norm_of_nonneg (mul_nonneg (hA x)
      (realConvolution_nonneg (.of_forall hf₀) (.of_forall hg₀) x))]
    exact hx
  have hm : AEStronglyMeasurable (fun x => A x * realConvolution f g x) volume :=
    (hAm.mul (measurable_realConvolution hfm hgm)).aestronglyMeasurable
  have hsum := hleft.add hright_mem
  refine ⟨hsum.mono' hm hdom, ?_⟩
  calc
    _ ≤ lpNorm (realConvolution (fun y => B y * f y) g +
          realConvolution f (fun y => C y * g y)) 2 volume := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hsum.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hdom)
    _ ≤ lpNorm (realConvolution (fun y => B y * f y) g) 2 volume +
        lpNorm (realConvolution f (fun y => C y * g y)) 2 volume :=
      lpNorm_add_le hleft (by norm_num)
    _ ≤ _ := add_le_add (by simpa only [mul_comm] using hleft_norm) hright_norm

/-- A maximum bound on the output weight yields the weighted binary Young estimate.
The weighted convolution is in `L²`, with one weighted `L²` input norm and one
unweighted integral in each term of the bound. -/
theorem weighted_young_convolution_two {f g A B C : Space → ℝ}
    (hf : Integrable f) (hg : Integrable g)
    (hf₀ : ∀ᵐ x : Space, 0 ≤ f x) (hg₀ : ∀ᵐ x : Space, 0 ≤ g x)
    (hAm : Measurable A) (hBm : Measurable B) (hCm : Measurable C)
    (hA : ∀ x, 0 ≤ A x) (hB : ∀ x, 0 ≤ B x) (hC : ∀ x, 0 ≤ C x)
    (hmax : ∀ x y, A (x + y) ≤ max (B x) (C y))
    (hfB : MemLp (fun x => B x * f x) 2 volume)
    (hgC : MemLp (fun x => C x * g x) 2 volume) :
    MemLp (fun x => A x * realConvolution f g x) 2 volume ∧
      lpNorm (fun x => A x * realConvolution f g x) 2 volume ≤
        lpNorm (fun x => B x * f x) 2 volume * (∫ x, g x) +
          (∫ x, f x) * lpNorm (fun x => C x * g x) 2 volume := by
  obtain ⟨f', hf'm, hf'₀, hff'⟩ :=
    exists_measurable_nonneg_ae_eq hf.aestronglyMeasurable hf₀
  obtain ⟨g', hg'm, hg'₀, hgg'⟩ :=
    exists_measurable_nonneg_ae_eq hg.aestronglyMeasurable hg₀
  have hBff' : (fun x => B x * f x) =ᵐ[volume] (fun x => B x * f' x) :=
    hff'.mono fun x hx => congrArg (B x * ·) hx
  have hCgg' : (fun x => C x * g x) =ᵐ[volume] (fun x => C x * g' x) :=
    hgg'.mono fun x hx => congrArg (C x * ·) hx
  rw [realConvolution_congr_ae hff' hgg', integral_congr_ae hff', integral_congr_ae hgg',
    ← toReal_eLpNorm (f := fun x => B x * f x), eLpNorm_congr_ae hBff', toReal_eLpNorm,
    ← toReal_eLpNorm (f := fun x => C x * g x), eLpNorm_congr_ae hCgg', toReal_eLpNorm]
  exact weighted_young_convolution_two_of_measurable
    ((integrable_congr hff').mp hf) ((integrable_congr hgg').mp hg) hf'm hg'm hf'₀ hg'₀
    hAm hBm hCm hA hB hC hmax (hfB.ae_eq hBff') (hgC.ae_eq hCgg')

end NLW
