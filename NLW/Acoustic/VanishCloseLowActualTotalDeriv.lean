module

public import NLW.Acoustic.VanishCloseLowActualAdjoint
public import NLW.Acoustic.VanishCloseLowActualEvolve

import all NLW.Acoustic.VanishCloseLowActualAdjoint
import all NLW.Acoustic.VanishCloseLowActualEvolve
import all NLW.Acoustic.VanishCloseLowActualSystem
import all NLW.Acoustic.VanishCloseLowActualPairing
import NLW.Scalar.HighCrossSchwartzKernels
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The total time derivative of a pairing

Step 3 of the proof of Lemma 8.11. The energy identity of a row integrates the time derivative of
the pairing `⟨Op(q) Y, Y⟩` over all times. For fields which vanish outside a compact time interval
the integral is zero. The adjoint of an operator of order one is used on fields with one additional
weight.

* `VanishCloseLowActualSymbol.inner_op_one`: the adjoint for symbols of order one.
* `VanishCloseLowActualSymbol.integral_total_deriv`: the integrated product rule.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

variable {u u' v v' : FT → ℂ} {a b C : ℝ} {q q' : Sym}

/-- The midpoint kernel of an amplitude of order one, on a field with one additional weight. -/
private theorem integrable_kernel_one (hq : VanishCloseLowActualFamily q 1 C) (hu : Le 1 u a)
    (hv : Le 0 v b) : Integrable (highPhysicalMidpointKernel id q u v) (Measure.prod ν₀ MFT) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous
  let Q (t : ℝ) (z x : Space) : ℂ := (((J (x - (1 / 2 : ℝ) • z))⁻¹ : ℝ) : ℂ) * q t z x
  have hQm : Measurable fun p : ℝ × Space × Space ↦ Q p.1 p.2.1 p.2.2 :=
    (Complex.measurable_ofReal.comp (hJ.measurable.comp (by fun_prop)).inv).mul hq.measurable
  have he : highPhysicalMidpointKernel id q u v =
      highPhysicalMidpointKernel id Q (spatialFourierWeight 1 u) v := by
    funext x
    have h₁ : x.2.2 - (1 / 2 : ℝ) • x.1 - (1 / 2 : ℝ) • x.1 = x.2.2 - x.1 := by module
    have h₂ : (J (x.2.2 - x.1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (japaneseBracket_pos _).ne'
    simp only [highPhysicalMidpointKernel, Q, id_eq, h₁, spatialFourierWeight, Real.rpow_one,
      Complex.real_smul, Complex.ofReal_inv]
    field_simp
  rw [he]
  have hm : Measurable (spatialFourierWeight 1 u) :=
    ((continuous_japaneseBracket_rpow 1).measurable.comp measurable_snd).smul hu.measurable
  refine integrable_high_separated_shift_kernel (A := fun z ↦ (2 * J z) ^ (8 : ℕ) * C) measurable_id
    hQm (integrable_lowActual_bracket_pow_eight.mul_const _) (fun t z x ↦ ?_) hm hv.measurable
    hu.memLp (unweighted hv)
  have hp := japaneseBracket_pos (x - (1 / 2 : ℝ) • z)
  have hz := one_le_japaneseBracket z
  have h₁ : J x ≤ (2 * J z) * J (x - (1 / 2 : ℝ) • z) := by
    have h := (bracket_shift_le (x - (1 / 2 : ℝ) • z) z).2
    rwa [sub_add_cancel] at h
  have h₂ := hq.norm_le t z x
  rw [Real.rpow_one] at h₂
  have h₃ : 2 * J z ≤ (2 * J z) ^ (8 : ℕ) := le_self_pow₀ (by linarith only [hz]) (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_le_iff₀ hp]
  calc _ ≤ C * ((2 * J z) * J (x - (1 / 2 : ℝ) • z)) :=
        h₂.trans (mul_le_mul_of_nonneg_left h₁ hq.nonneg)
    _ = J (x - (1 / 2 : ℝ) • z) * (C * (2 * J z)) := by ring
    _ ≤ J (x - (1 / 2 : ℝ) • z) * (C * (2 * J z) ^ (8 : ℕ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hq.nonneg) hp.le
    _ = _ := by ring

private theorem integral_midpoint_eq_of_integrable
    (h : Integrable (highPhysicalMidpointKernel id q u v) (Measure.prod ν₀ MFT)) :
    ∫ x, highPhysicalMidpointKernel id q u v x ∂(Measure.prod ν₀ MFT) =
      vanishCloseLowActualInner (vanishCloseLowActualOp q u) v := by
  have := isFiniteMeasure_highSignedShiftMeasure
  rw [integral_prod_symm _ h]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact integral_mul_const (conj (v x)) fun z : Space ↦
    q x.1 z (x.2 - (1 / 2 : ℝ) • z) * u (x.1, x.2 - z)

private theorem integral_midpoint_adjoint_one (hq : VanishCloseLowActualFamily q 1 C)
    (hu : Measurable u) (hv : Measurable v) (hq' : ∀ t z ξ, q' t z ξ = conj (q t (-z) ξ)) :
    ∫ x, highPhysicalMidpointKernel id q' v u x ∂(Measure.prod ν₀ MFT) =
      conj (∫ x, highPhysicalMidpointKernel id q u v x ∂(Measure.prod ν₀ MFT)) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  have hneg : MeasurePreserving (fun z : Space ↦ -z) ν₀ ν₀ :=
    ⟨measurable_neg, high_signed_shift_measure_map_neg⟩
  have hshift (z : Space) : MeasurePreserving (fun x : FT ↦ (x.1, x.2 - z)) MFT MFT :=
    (MeasurePreserving.id _).prod (measurePreserving_sub_right volume z)
  have he : MeasurePreserving (fun p : Space × FT ↦ (-p.1, (p.2.1, p.2.2 - p.1)))
      (Measure.prod ν₀ MFT) (Measure.prod ν₀ MFT) :=
    hneg.skew_product (g := fun (z : Space) (x : FT) ↦ (x.1, x.2 - z)) (by fun_prop)
      (.of_forall fun z ↦ (hshift z).map_eq)
  have hm' : Measurable fun p : ℝ × Space × Space ↦ q' p.1 p.2.1 p.2.2 := by
    simp only [hq']
    exact Complex.continuous_conj.measurable.comp (hq.measurable.comp
      (f := fun p : ℝ × Space × Space ↦ (p.1, -p.2.1, p.2.2)) (by fun_prop))
  have hk : Measurable (highPhysicalMidpointKernel id q' v u) := by
    unfold highPhysicalMidpointKernel
    refine ((hm'.comp (f := fun p : Space × FT ↦ (p.2.1, p.1, p.2.2 - (1 / 2 : ℝ) • id p.1))
      (by fun_prop)).mul (hv.comp (f := fun p : Space × FT ↦ (p.2.1, p.2.2 - id p.1))
        (by fun_prop))).mul (Complex.continuous_conj.measurable.comp (hu.comp measurable_snd))
  have hc := integral_map (μ := Measure.prod ν₀ MFT) he.measurable.aemeasurable
    (f := highPhysicalMidpointKernel id q' v u) hk.aestronglyMeasurable
  rw [he.map_eq] at hc
  rw [hc, ← integral_conj]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have h₁ : p.2.2 - p.1 - (1 / 2 : ℝ) • -p.1 = p.2.2 - (1 / 2 : ℝ) • p.1 := by module
  have h₂ : p.2.2 - p.1 - -p.1 = p.2.2 := by module
  simp only [highPhysicalMidpointKernel, id_eq, h₁, h₂, hq', neg_neg, map_mul, Complex.conj_conj]
  ring

namespace VanishCloseLowActualSymbol

variable {K : Set Space} {y₀ : Space} {M M' : ℝ} {s s' : Sym}

/-- The quantization of the conjugate symbol is the adjoint, for symbols of order one. -/
theorem inner_op_one (h : VanishCloseLowActualSymbol K y₀ 1 M s) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hu : Le 1 u a) (hv : Le 1 v b) :
    vanishCloseLowActualInner (Op y₀ s u) v =
      vanishCloseLowActualInner u (Op y₀ (fun t y ξ ↦ conj (s t y ξ)) v) := by
  obtain ⟨_, _, hD⟩ := exists_lowActual_family hK hy₀ (j := 1) h.nonneg
  have h₁ := integral_midpoint_eq_of_integrable
    (integrable_kernel_one (hD _ h) hu (hv.of_le zero_le_one))
  have h₂ := integral_midpoint_eq_of_integrable
    (integrable_kernel_one (hD _ h.conj_symbol) hv (hu.of_le zero_le_one))
  have h₃ := integral_midpoint_adjoint_one (hD _ h) hu.measurable hv.measurable
    (q' := fun t ↦ vanishCloseLowActualAmp y₀ fun y ξ ↦ conj (s t y ξ))
    fun t z ξ ↦ vanishCloseLowActualAmp_conj y₀ (s t) z ξ
  rw [h₂, h₁] at h₃
  have h₄ := congrArg conj h₃
  rw [Complex.conj_conj, conj_vanishCloseLowActualInner] at h₄
  exact h₄.symm

/-- The time derivative of a pairing of two fields which vanish outside a compact interval of positive
times has the integral zero. -/
theorem integral_total_deriv (hs : VanishCloseLowActualSymbol K y₀ 0 M s)
    (hs' : VanishCloseLowActualSymbol K y₀ 0 M' s') (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hsm : ∀ ξ, ContDiff ℝ 1 fun p : ℝ × Space ↦ s p.1 p.2 ξ)
    (hd : ∀ t > 0, ∀ y ξ, HasDerivAt (fun r ↦ s r y ξ) (s' t y ξ) t)
    (hdu : ∀ t ξ, HasDerivAt (fun r ↦ u (r, ξ)) (u' (t, ξ)) t)
    (hdv : ∀ t ξ, HasDerivAt (fun r ↦ v (r, ξ)) (v' (t, ξ)) t) {a₀ R : ℝ} (ha₀ : 0 < a₀)
    (hz : ∀ t, t ≤ a₀ ∨ R ≤ t → ∀ ξ, u (t, ξ) = 0 ∧ v (t, ξ) = 0) {a' b' : ℝ} (hu : Le 0 u a)
    (hu' : Le 0 u' a') (hv : Le 0 v b) (hv' : Le 0 v' b') :
    vanishCloseLowActualInner (Op y₀ s' u) v + vanishCloseLowActualInner (Op y₀ s u') v +
      vanishCloseLowActualInner (Op y₀ s u) v' = 0 := by
  have := isFiniteMeasure_highSignedShiftMeasure
  obtain ⟨D, -, hD⟩ := exists_lowActual_family hK hy₀ (j := 0) hs.nonneg
  obtain ⟨D', -, hD'⟩ := exists_lowActual_family hK hy₀ (j := 0) hs'.nonneg
  have fs := hD s hs
  have fs' := hD' s' hs'
  have i₁ := integrable_vanishCloseLowActual_kernel fs' hu hv
  have i₂ := integrable_vanishCloseLowActual_kernel fs hu' hv
  have i₃ := integrable_vanishCloseLowActual_kernel fs hu hv'
  let q := fun t ↦ vanishCloseLowActualAmp y₀ (s t)
  let q' := fun t ↦ vanishCloseLowActualAmp y₀ (s' t)
  let F (p : Space × FT) : ℂ := highPhysicalMidpointKernel id q' u v p +
    highPhysicalMidpointKernel id q u' v p + highPhysicalMidpointKernel id q u v' p
  have hF : Integrable F (Measure.prod ν₀ MFT) := (i₁.add i₂).add i₃
  have hsum : ∫ p, F p ∂(Measure.prod ν₀ MFT) = vanishCloseLowActualInner (Op y₀ s' u) v +
      vanishCloseLowActualInner (Op y₀ s u') v + vanishCloseLowActualInner (Op y₀ s u) v' := by
    have e₁ := integral_midpoint_eq_vanishCloseLowActualInner fs' hu hv
    have e₂ := integral_midpoint_eq_vanishCloseLowActualInner fs hu' hv
    have e₃ := integral_midpoint_eq_vanishCloseLowActualInner fs hu hv'
    have e₄ := integral_add i₁ i₂
    have e₅ := integral_add (i₁.add i₂) i₃
    exact e₅.trans (congrArg₂ (· + ·) (e₄.trans (congrArg₂ (· + ·) e₁ e₂)) e₃)
  rw [← hsum, integral_prod _ hF]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hF.prod_right_ae] with z hFz
  change ∫ x, F (z, x) ∂MFT = 0
  rw [integral_prod_symm _ hFz]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hFz.prod_left_ae] with ξ hFξ
  change ∫ t, F (z, (t, ξ)) = 0
  let f (t : ℝ) : ℂ := highPhysicalMidpointKernel id q u v (z, (t, ξ))
  have hf₀ (t : ℝ) (ht : t ≤ a₀ ∨ R ≤ t) : f t = 0 := by
    simp only [f, highPhysicalMidpointKernel, (hz t ht _).1, mul_zero, zero_mul]
  have hder (t : ℝ) : HasDerivAt f (F (z, (t, ξ))) t := by
    rcases lt_or_ge t a₀ with ht | ht
    · have h₀ : F (z, (t, ξ)) = 0 := by
        have h₁ := hz t (.inl ht.le)
        simp only [F, highPhysicalMidpointKernel, (h₁ _).1, (h₁ _).2, map_zero, mul_zero, zero_mul,
          add_zero]
      rw [h₀]
      refine (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds ht] with r hr using hf₀ r (.inl (le_of_lt hr))
    · have h₁ := hasDerivAt_amp hK hsm hs.exterior (hd t (ha₀.trans_le ht)) z
        (ξ - (1 / 2 : ℝ) • z)
      have h₂ := (h₁.mul (hdu t (ξ - z))).mul (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hdv t ξ))
      refine h₂.congr_deriv ?_
      simp only [F, highPhysicalMidpointKernel, q, q', id_eq]
      change (_ * _ + _ * _) * conj (v (t, ξ)) + (_ * _) * conj (v' (t, ξ)) = _
      ring
  have h₀ := integral_of_hasDerivAt_of_tendsto (f := f) hder hFξ (m := 0) (n := 0)
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot a₀] with t ht using (hf₀ t (.inl ht)).symm))
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop R] with t ht using (hf₀ t (.inr ht)).symm))
  rw [h₀, sub_zero]

end VanishCloseLowActualSymbol

end NLW
