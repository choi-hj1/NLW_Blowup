module

public import NLW.Scalar.AbsoluteConvolution
public import NLW.Scalar.TerminalTail

import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalPotential
import NLW.Scalar.TerminalProduct
import NLW.Scalar.WeylBound
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! # Terminal decay under potential multiplication

A fixed inverse-scale loss in a weighted Fourier moment of the potential
is absorbed by increasing the inverse time exponent of the input profile.
-/

public section

namespace NLW

open Filter MeasureTheory Set

/-- Weighted Young's inequality at any natural Sobolev order. Convolution by
a coefficient with a finite moment of order `n` preserves weighted spatial
`L²` and has operator norm at most `2 ^ n` times that moment. The convolution
integrand is integrable for almost every output frequency. -/
theorem terminal_young_nat_memLp_and_lpNorm_le {n : ℕ} {c z : Space → ℂ}
    (hc : Measurable c)
    (hmoment : Integrable (fun η ↦ japaneseBracket η ^ n * ‖c η‖))
    (hz : MemLp (fun ξ ↦ japaneseBracket ξ ^ n • z ξ) 2 volume) :
    (∀ᵐ ξ : Space, Integrable (fun η ↦ c η * z (ξ - η))) ∧
    MemLp (fun ξ ↦ japaneseBracket ξ ^ n • complexConvolution c z ξ) 2 volume ∧
    lpNorm (fun ξ ↦ japaneseBracket ξ ^ n • complexConvolution c z ξ) 2 volume ≤
      ((2 : ℝ) ^ n * ∫ η, japaneseBracket η ^ n * ‖c η‖) *
        lpNorm (fun ξ ↦ japaneseBracket ξ ^ n • z ξ) 2 volume := by
  have hmajor (η : Space) :
      ‖c η‖ * (2 * japaneseBracket η) ^ |(n : ℝ)| =
        (2 : ℝ) ^ n * (japaneseBracket η ^ n * ‖c η‖) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _), Real.rpow_natCast, mul_pow]
    ac_rfl
  obtain ⟨hint, hmem, hnorm⟩ := memLp_weylShiftIntegral (μ := volume)
    (q := fun η _ ↦ c η) (A := fun η ↦ ‖c η‖) (n : ℝ) 0
    (hc.comp measurable_fst) (.of_forall fun η x ↦ by rw [Real.rpow_zero, mul_one])
    (by simpa only [sub_zero, abs_zero, add_zero, hmajor] using hmoment.const_mul ((2 : ℝ) ^ n))
    (by simpa only [Real.rpow_natCast] using hz)
  exact ⟨hint,
    by simpa only [sub_zero, Real.rpow_natCast, weylShiftIntegral, complexConvolution] using hmem,
    by simpa only [sub_zero, abs_zero, add_zero, hmajor, integral_const_mul,
      Real.rpow_natCast, weylShiftIntegral, complexConvolution] using hnorm⟩

local notation "τ" => (fun b : ℝ ↦ volume.restrict (Ioi b))

/-- A jointly measurable coefficient whose weighted spatial `L¹` moment of
order `n` is bounded by `C * H t ^ (-B)` preserves terminal decay of a jointly
measurable Fourier profile at order `n`. The convolution integral is absolutely
integrable at almost every time and output frequency. -/
theorem scalarTailDecay.complexConvolution {H : ℝ → ℝ} {b B C : ℝ} {n : ℕ}
    {c z : ℝ → Space → ℂ}
    (hzDecay : scalarTailDecay H japaneseBracket n b volume (Function.uncurry z))
    (hH : Measurable H) (hHpos : ∀ t, 0 < H t) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hc : Measurable (Function.uncurry c)) (hz : Measurable (Function.uncurry z))
    (hcMoment : ∀ᵐ t ∂τ b,
      Integrable (fun η ↦ japaneseBracket η ^ n * ‖c t η‖) ∧
      (∫ η, japaneseBracket η ^ n * ‖c t η‖) ≤ C * H t ^ (-B)) :
    (∀ᵐ p ∂(τ b).prod (volume : Measure Space),
      Integrable (fun η ↦ c p.1 η * z p.1 (p.2 - η))) ∧
    scalarTailDecay H japaneseBracket n b volume
      (fun p ↦ NLW.complexConvolution (c p.1) (z p.1) p.2) := by
  let f (p : ℝ × Space) := japaneseBracket p.2 ^ n • z p.1 p.2
  let g (p : ℝ × Space) := japaneseBracket p.2 ^ n • NLW.complexConvolution (c p.1) (z p.1) p.2
  let w (m : ℝ) (t : ℝ) := H t ^ (-m)
  have hbracket : Measurable (fun p : ℝ × Space ↦ japaneseBracket p.2 ^ n) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const n
  have hf : Measurable f := hbracket.smul hz
  have hg : Measurable g := hbracket.smul (measurable_complexConvolution hc hz)
  have hw (m : ℝ) : Measurable (w m) := hH.pow_const _
  have hwpos (m : ℝ) : ∀ᵐ t ∂τ b, 0 < w m t :=
    .of_forall fun t ↦ Real.rpow_pos_of_pos (hHpos t) _
  have hY := hcMoment.mono fun t ht (hs : MemLp (fun ξ ↦ f (t, ξ)) 2 volume) ↦
    terminal_young_nat_memLp_and_lpNorm_le (hc.comp measurable_prodMk_left) ht.1 hs
  have hinput (m : ℝ) (hm : 0 < m) :
      MemLp (fun p ↦ w m p.1 • f p) 2 ((τ b).prod volume) := by
    simpa only [w, f, mul_smul, Function.uncurry] using hzDecay m hm
  refine ⟨?_, ?_⟩
  · have hkernel : Measurable
        (fun p : (ℝ × Space) × Space ↦ c p.1.1 p.2 * z p.1.1 (p.1.2 - p.2)) :=
      (hc.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (hz.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_integrable hkernel.stronglyMeasurable)).2
    have hs := ((memLp_two_prod_smul_iff_slice hf (hw 1) (hwpos 1)).mp
      (hinput 1 one_pos)).1
    filter_upwards [hY, hs] with t ht hst
    exact (ht hst).1
  · intro m hm
    have hcost (t : ℝ) :
        w m t * ((2 : ℝ) ^ n * (C * H t ^ (-B))) =
          ((2 : ℝ) ^ n * C) * w (m + B) t := by
      dsimp [w]
      rw [show -(m + B) = -m + -B by ring, Real.rpow_add (hHpos t)]
      ring
    have hspace : ∀ᵐ t ∂τ b, MemLp (fun ξ ↦ f (t, ξ)) 2 volume →
        MemLp (fun ξ ↦ g (t, ξ)) 2 volume ∧
          lpNorm (fun ξ ↦ g (t, ξ)) 2 volume ≤
            ((2 : ℝ) ^ n * (C * H t ^ (-B))) * lpNorm (fun ξ ↦ f (t, ξ)) 2 volume := by
      filter_upwards [hY, hcMoment] with t ht htMoment hs
      obtain ⟨_, hm, hn⟩ := ht hs
      exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left htMoment.2 (pow_nonneg zero_le_two _)) lpNorm_nonneg)⟩
    obtain ⟨_, hout, _⟩ := memLp_two_prod_smul_and_lpNorm_le_of_slice hf hg
      (hw (m + B)) (hw m) (hwpos (m + B)) (hwpos m)
      (mul_nonneg (pow_nonneg zero_le_two _) hC) (.of_forall fun t ↦ (hcost t).le)
      (hinput (m + B) (add_pos_of_pos_of_nonneg hm hB)) hspace
    simpa only [g, w, ← mul_smul] using hout

end NLW
