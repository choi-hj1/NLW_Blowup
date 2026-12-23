module

public import NLW.Scalar.BackwardBracket
public import NLW.Scalar.WeylBound
public import NLW.Scalar.WeylTail

import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring

/-! # Fourier commutator estimates for backward evolution

A common sixth moment of the coefficient controls the three spatial commutators used in Section 9.3.
-/

public section

namespace NLW

open MeasureTheory
open scoped BigOperators

/-- Integrate a coefficient in the shift variable, with a symbol depending on the
output and input frequencies. The coefficient includes the Fourier normalization. -/
@[expose] noncomputable def backwardFourierShift (μ : Measure Space)
    (a : Space → ℂ) (p : Space → Space → ℂ) (u : Space → ℂ) (ξ : Space) : ℂ :=
  ∫ z, p ξ (ξ - z) * (a z * u (ξ - z)) ∂μ

/-- The skew transport commutator for one coefficient component. -/
@[expose] noncomputable def backwardTransportCommutator (μ : Measure Space)
    (a : Space → ℂ) (l : ℝ) (i : Fin 3) (u : Space → ℂ) : Space → ℂ :=
  backwardFourierShift μ a (fun ξ η ↦ backwardTransportShift l ξ η i) u

/-- The negative divergence-form commutator for one coefficient component. -/
@[expose] noncomputable def backwardDivergenceCommutator (μ : Measure Space)
    (a : Space → ℂ) (l : ℝ) (i k : Fin 3) (u : Space → ℂ) : Space → ℂ :=
  backwardFourierShift μ a (fun ξ η ↦ backwardDivergenceShift l ξ η i k) u

/-- Absolute sixth Fourier moment, including the zeroth moment via the bracket. -/
@[expose] noncomputable def backwardCoefficientMoment (μ : Measure Space) (a : Space → ℂ) : ℝ :=
  ∫ z, japaneseBracket z ^ (6 : ℕ) * ‖a z‖ ∂μ

private theorem backward_shift_majorant_le (z : Space) :
    3 * ‖z‖ * (1 + ‖z‖) ^ (3 : ℕ) * (2 * japaneseBracket z) ^ 2 ≤
      96 * japaneseBracket z ^ (6 : ℕ) := by
  have hnorm := norm_le_japaneseBracket z
  have hone := one_le_japaneseBracket z
  have hbase : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by linarith only [hnorm, hone]
  calc
    _ ≤ 3 * japaneseBracket z * (2 * japaneseBracket z) ^ (3 : ℕ) *
        (2 * japaneseBracket z) ^ 2 := by gcongr
    _ = _ := by ring

private theorem norm_backward_shifts_le_sixth (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4)
    (ξ η : Space) (i k : Fin 3) :
    ‖backwardTransportShift ((j : ℝ) - 1) ξ η i‖ ≤
        (96 * japaneseBracket (ξ - η) ^ (6 : ℕ)) * japaneseBracket η ^ ((j : ℝ) - 1) ∧
      japaneseBracket ξ * ‖backwardTransportShift ((j : ℝ) - 1) ξ η i‖ ≤
        (96 * japaneseBracket (ξ - η) ^ (6 : ℕ)) * japaneseBracket η ^ (j : ℝ) ∧
      ‖backwardDivergenceShift ((j : ℝ) - 1) ξ η i k‖ ≤
        (96 * japaneseBracket (ξ - η) ^ (6 : ℕ)) * japaneseBracket η ^ (j : ℝ) := by
  obtain ⟨h₁, h₂, h₃⟩ := backward_commutator_shift_bounds j hj₀ hj₁ ξ η i k
  have h (r : ℝ) := mul_le_mul_of_nonneg_right (backward_shift_majorant_le (ξ - η))
    (Real.rpow_nonneg (japaneseBracket_pos η).le r)
  exact ⟨h₁.trans (h _), h₂.trans (h _), h₃.trans (h _)⟩

private theorem memLp_backward_fourier_shift {μ : Measure Space} [SFinite μ]
    {a u : Space → ℂ} {p : Space → Space → ℂ} {w : Space → ℝ} {r : ℝ}
    (ha : AEStronglyMeasurable a μ)
    (hp : Measurable (Function.uncurry p)) (hw : Measurable w)
    (hw₀ : ∀ ξ, 0 ≤ w ξ)
    (hm : Integrable (fun z ↦ japaneseBracket z ^ (6 : ℕ) * ‖a z‖) μ)
    (hu : MemLp (fun η ↦ japaneseBracket η ^ r • u η) 2 volume)
    (hdom : ∀ ξ η, w ξ * ‖p ξ η‖ ≤
      (96 * japaneseBracket (ξ - η) ^ (6 : ℕ)) * japaneseBracket η ^ r) :
    MemLp (fun ξ ↦ w ξ • backwardFourierShift μ a p u ξ) 2 volume ∧
      lpNorm (fun ξ ↦ w ξ • backwardFourierShift μ a p u ξ) 2 volume ≤
        (96 * backwardCoefficientMoment μ a) *
          lpNorm (fun η ↦ japaneseBracket η ^ r • u η) 2 volume := by
  let K (ξ z : Space) := w ξ • (p ξ (ξ - z) * (a z * u (ξ - z)))
  let B (z : Space) := 96 * (japaneseBracket z ^ (6 : ℕ) * ‖a z‖)
  have huₘ : AEStronglyMeasurable u volume := by
    have h : AEStronglyMeasurable (fun η : Space ↦ (japaneseBracket η ^ r)⁻¹) volume :=
      ((continuous_japaneseBracket_rpow r).inv₀
      (fun η ↦ (Real.rpow_pos_of_pos (japaneseBracket_pos η) r).ne')).aestronglyMeasurable
    exact (h.smul hu.aestronglyMeasurable).congr (.of_forall fun η ↦
      inv_smul_smul₀ (Real.rpow_pos_of_pos (japaneseBracket_pos η) r).ne' (u η))
  have hsub : QuasiMeasurePreserving (fun p : Space × Space ↦ p.1 - p.2)
      ((volume : Measure Space).prod μ) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume μ).quasiMeasurePreserving
  have hK : AEStronglyMeasurable (Function.uncurry K) ((volume : Measure Space).prod μ) :=
    (hw.comp measurable_fst).aestronglyMeasurable.smul
      ((hp.comp (measurable_fst.prodMk (measurable_fst.sub measurable_snd))).aestronglyMeasurable.mul
        ((ha.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).mul
          (huₘ.comp_quasiMeasurePreserving hsub)))
  have hB₀ : ∀ᵐ z ∂μ, 0 ≤ B z := .of_forall fun z ↦ by
    dsimp only [B]
    positivity
  have hbound : ∀ᵐ ξ ∂(volume : Measure Space), ∀ᵐ z ∂μ,
      ‖K ξ z‖ ≤ B z * ‖japaneseBracket (ξ - z) ^ r • u (ξ - z)‖ := by
    refine .of_forall fun ξ ↦ .of_forall fun z ↦ ?_
    have h := hdom ξ (ξ - z)
    rw [sub_sub_cancel] at h
    simp only [K, norm_smul, Real.norm_of_nonneg (hw₀ ξ), norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos (ξ - z)).le r)]
    calc
      _ = (w ξ * ‖p ξ (ξ - z)‖) * (‖a z‖ * ‖u (ξ - z)‖) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right h
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by dsimp only [B]; ring)
  have h := (memLp_integral_of_norm_le_shift hK (hm.const_mul 96) hB₀ hu hbound).2
  simpa only [K, B, integral_smul, integral_const_mul, backwardFourierShift,
    backwardCoefficientMoment] using h

private theorem continuous_backwardTransportShift (l : ℝ) (i : Fin 3) :
    Continuous (fun p : Space × Space ↦ backwardTransportShift l p.1 p.2 i) := by
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact (continuous_const.mul
    (Complex.continuous_ofReal.comp (((hi.comp continuous_fst).add
      (hi.comp continuous_snd)).div_const 2))).mul
    (Complex.continuous_ofReal.comp (((continuous_japaneseBracket_rpow l).comp continuous_fst).sub
      ((continuous_japaneseBracket_rpow l).comp continuous_snd)))

private theorem continuous_backwardDivergenceShift (l : ℝ) (i k : Fin 3) :
    Continuous (fun p : Space × Space ↦ backwardDivergenceShift l p.1 p.2 i k) := by
  have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  have hk := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
  exact (Complex.continuous_ofReal.comp ((hi.comp continuous_fst).mul
    (hk.comp continuous_snd))).mul
    (Complex.continuous_ofReal.comp (((continuous_japaneseBracket_rpow l).comp continuous_fst).sub
      ((continuous_japaneseBracket_rpow l).comp continuous_snd)))

/-- At order j - 1, the skew transport commutator maps weighted Fourier L²
of order j - 1 into L². -/
theorem memLp_backward_transport_commutator {μ : Measure Space} [SFinite μ]
    {a u : Space → ℂ} (ha : AEStronglyMeasurable a μ)
    (hm : Integrable (fun z ↦ japaneseBracket z ^ (6 : ℕ) * ‖a z‖) μ)
    (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4) (i : Fin 3)
    (hu : MemLp (fun η ↦ japaneseBracket η ^ ((j : ℝ) - 1) • u η) 2 volume) :
    MemLp (backwardTransportCommutator μ a ((j : ℝ) - 1) i u) 2 volume ∧
      lpNorm (backwardTransportCommutator μ a ((j : ℝ) - 1) i u) 2 volume ≤
        (96 * backwardCoefficientMoment μ a) *
          lpNorm (fun η ↦ japaneseBracket η ^ ((j : ℝ) - 1) • u η) 2 volume := by
  have h := memLp_backward_fourier_shift
    (p := fun ξ η ↦ backwardTransportShift ((j : ℝ) - 1) ξ η i) (w := fun _ ↦ 1) ha
    (continuous_backwardTransportShift ((j : ℝ) - 1) i).measurable
    measurable_const (fun _ ↦ zero_le_one) hm hu (fun ξ η ↦ by
      simpa only [one_mul] using (norm_backward_shifts_le_sixth j hj₀ hj₁ ξ η i i).1)
  simpa only [one_smul, backwardTransportCommutator] using h

/-- The skew transport commutator with one full output bracket requires input
order j. The output norm is the Fourier H¹ norm of the commutator. -/
theorem memLp_japaneseBracket_smul_backward_transport_commutator
    {μ : Measure Space} [SFinite μ] {a u : Space → ℂ}
    (ha : AEStronglyMeasurable a μ)
    (hm : Integrable (fun z ↦ japaneseBracket z ^ (6 : ℕ) * ‖a z‖) μ)
    (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4) (i : Fin 3)
    (hu : MemLp (fun η ↦ japaneseBracket η ^ (j : ℝ) • u η) 2 volume) :
    MemLp (fun ξ ↦ japaneseBracket ξ • backwardTransportCommutator μ a ((j : ℝ) - 1) i u ξ)
      2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ • backwardTransportCommutator μ a ((j : ℝ) - 1) i u ξ)
        2 volume ≤ (96 * backwardCoefficientMoment μ a) *
          lpNorm (fun η ↦ japaneseBracket η ^ (j : ℝ) • u η) 2 volume :=
  memLp_backward_fourier_shift ha
    (continuous_backwardTransportShift ((j : ℝ) - 1) i).measurable
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
    (fun ξ ↦ (japaneseBracket_pos ξ).le) hm hu
    (fun ξ η ↦ (norm_backward_shifts_le_sixth j hj₀ hj₁ ξ η i i).2.1)

/-- The negative divergence-form commutator at order j - 1 maps weighted
Fourier L² of order j into L². -/
theorem memLp_backward_divergence_commutator {μ : Measure Space} [SFinite μ]
    {a u : Space → ℂ} (ha : AEStronglyMeasurable a μ)
    (hm : Integrable (fun z ↦ japaneseBracket z ^ (6 : ℕ) * ‖a z‖) μ)
    (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4) (i k : Fin 3)
    (hu : MemLp (fun η ↦ japaneseBracket η ^ (j : ℝ) • u η) 2 volume) :
    MemLp (backwardDivergenceCommutator μ a ((j : ℝ) - 1) i k u) 2 volume ∧
      lpNorm (backwardDivergenceCommutator μ a ((j : ℝ) - 1) i k u) 2 volume ≤
        (96 * backwardCoefficientMoment μ a) *
          lpNorm (fun η ↦ japaneseBracket η ^ (j : ℝ) • u η) 2 volume := by
  have h := memLp_backward_fourier_shift
    (p := fun ξ η ↦ backwardDivergenceShift ((j : ℝ) - 1) ξ η i k) (w := fun _ ↦ 1) ha
    (continuous_backwardDivergenceShift ((j : ℝ) - 1) i k).measurable
    measurable_const (fun _ ↦ zero_le_one) hm hu (fun ξ η ↦ by
      simpa only [one_mul] using (norm_backward_shifts_le_sixth j hj₀ hj₁ ξ η i k).2.2)
  simpa only [one_smul, backwardDivergenceCommutator] using h

/-- Decay of order 60 controls the sixth moment and hence the constants in the
three commutator estimates. -/
theorem backward_coefficient_moment_of_decay {a : Space → ℂ} {A : ℝ}
    (ha : AEStronglyMeasurable a volume)
    (hdecay : ∀ᵐ z ∂(volume : Measure Space), ‖a z‖ ≤ A * japaneseBracket z ^ (-60 : ℤ)) :
    Integrable (fun z ↦ japaneseBracket z ^ (6 : ℕ) * ‖a z‖) ∧
      backwardCoefficientMoment volume a ≤ A * weylMomentConstant :=
  weyl_shift_moment ha hdecay (by norm_num : (6 : ℕ) ≤ 55)

/-- Apply the Fourier multiplier with symbol equal to the Japanese bracket to order l. -/
@[expose] noncomputable def backwardBracketMultiplier (l : ℝ) (u : Space → ℂ) : Space → ℂ :=
  fun ξ ↦ ((japaneseBracket ξ ^ l : ℝ) : ℂ) * u ξ

/-- The Fourier symbol of the coordinate derivative in the paper convention. -/
@[expose] noncomputable def backwardDerivativeSymbol (i : Fin 3) (ξ : Space) : ℂ :=
  Complex.I * (ξ i : ℂ)

/-- The skew transport operator on Fourier profiles. The average of the output
and input derivative symbols includes half the divergence of the coefficient. -/
@[expose] noncomputable def backwardTransportFourier (μ : Measure Space)
    (a : Space → ℂ) (i : Fin 3) (u : Space → ℂ) : Space → ℂ :=
  backwardFourierShift μ a
    (fun ξ η ↦ (backwardDerivativeSymbol i ξ + backwardDerivativeSymbol i η) / 2) u

/-- The Fourier operator for negative divergence form. The two derivative symbols
act at the output and input of the coefficient convolution, respectively. -/
@[expose] noncomputable def backwardDivergenceFourier (μ : Measure Space)
    (a : Space → ℂ) (i k : Fin 3) (u : Space → ℂ) : Space → ℂ :=
  backwardFourierShift μ a
    (fun ξ η ↦ -(backwardDerivativeSymbol i ξ * backwardDerivativeSymbol k η)) u

private theorem continuous_backwardDerivativeSymbol (i : Fin 3) :
    Continuous (backwardDerivativeSymbol i) :=
  continuous_const.mul (Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

private theorem integrable_backward_fourier_shift_integrand {μ : Measure Space}
    {a u : Space → ℂ} {p : Space → Space → ℂ} (ha : Integrable a μ)
    (hu : Continuous u) (hs : HasCompactSupport u) (ξ : Space) (hp : Continuous (p ξ)) :
    Integrable (fun z ↦ p ξ (ξ - z) * (a z * u (ξ - z))) μ := by
  have hcont : Continuous (fun η ↦ p ξ η * u η) := hp.mul hu
  obtain ⟨C, hC⟩ := (show IsCompact (tsupport u) from hs).exists_bound_of_continuousOn
    hcont.continuousOn
  have hbound (η : Space) : ‖p ξ η * u η‖ ≤ max C 0 := by
    by_cases hη : η ∈ tsupport u
    · exact (hC η hη).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hη, mul_zero, norm_zero]
      exact le_max_right _ _
  have hmeas : AEStronglyMeasurable (fun z : Space ↦ p ξ (ξ - z) * (a z * u (ξ - z))) μ :=
    (hp.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (ha.aestronglyMeasurable.mul (hu.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  refine (ha.norm.const_mul (max C 0)).mono' hmeas (.of_forall fun z ↦ ?_)
  rw [show p ξ (ξ - z) * (a z * u (ξ - z)) = (p ξ (ξ - z) * u (ξ - z)) * a z by ring, norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound _) (norm_nonneg _)

/-- On compact Fourier tests, commuting a continuous multiplier through a shift
operator inserts its output minus input symbol. Both compositions are defined
by absolutely convergent integrals at each output. -/
theorem backward_fourier_shift_commutator {μ : Measure Space}
    {a u m : Space → ℂ} {p : Space → Space → ℂ} (ha : Integrable a μ)
    (hu : Continuous u) (hs : HasCompactSupport u) (hm : Continuous m)
    (hp : ∀ ξ, Continuous (p ξ)) (ξ : Space) :
    backwardFourierShift μ a (fun x y ↦ p x y * (m x - m y)) u ξ =
      m ξ * backwardFourierShift μ a p u ξ -
        backwardFourierShift μ a p (fun η ↦ m η * u η) ξ := by
  have h₁ := (integrable_backward_fourier_shift_integrand ha hu hs ξ (hp ξ)).const_mul (m ξ)
  have hs' : HasCompactSupport (m * u) := hs.mul_left
  have h₂ : Integrable (fun z ↦ p ξ (ξ - z) * (a z * (m (ξ - z) * u (ξ - z)))) μ :=
    integrable_backward_fourier_shift_integrand (p := p) ha (hm.mul hu) hs' ξ (hp ξ)
  simp only [backwardFourierShift]
  rw [← integral_const_mul, ← integral_sub h₁ h₂]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    change p ξ (ξ - z) * (m ξ - m (ξ - z)) * (a z * u (ξ - z)) =
      m ξ * (p ξ (ξ - z) * (a z * u (ξ - z))) -
        p ξ (ξ - z) * (a z * (m (ξ - z) * u (ξ - z)))
    ring

/-- The integrated transport kernel equals the bracket multiplier composed with
skew transport minus the reverse composition on compact Fourier tests. -/
theorem backward_transport_commutator_eq {μ : Measure Space}
    {a u : Space → ℂ} (ha : Integrable a μ) (hu : Continuous u) (hs : HasCompactSupport u)
    (l : ℝ) (i : Fin 3) (ξ : Space) :
    backwardTransportCommutator μ a l i u ξ =
      backwardBracketMultiplier l (backwardTransportFourier μ a i u) ξ -
        backwardTransportFourier μ a i (backwardBracketMultiplier l u) ξ := by
  have h := backward_fourier_shift_commutator
    (m := fun η ↦ ((japaneseBracket η ^ l : ℝ) : ℂ))
    (p := fun x y ↦ (backwardDerivativeSymbol i x + backwardDerivativeSymbol i y) / 2)
    ha hu hs (Complex.continuous_ofReal.comp (continuous_japaneseBracket_rpow l))
    (fun _ ↦ (continuous_const.add (continuous_backwardDerivativeSymbol i)).div_const 2) ξ
  have hs' (x y : Space) :
      (backwardDerivativeSymbol i x + backwardDerivativeSymbol i y) / 2 *
        (((japaneseBracket x ^ l : ℝ) : ℂ) - ((japaneseBracket y ^ l : ℝ) : ℂ)) =
        backwardTransportShift l x y i := by
    simp only [backwardDerivativeSymbol, backwardTransportShift,
      Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    ring
  unfold backwardTransportCommutator backwardTransportFourier backwardBracketMultiplier
  simpa only [hs'] using h

/-- The integrated divergence kernel equals the bracket multiplier composed
with negative divergence form minus the reverse composition on compact Fourier tests. -/
theorem backward_divergence_commutator_eq {μ : Measure Space}
    {a u : Space → ℂ} (ha : Integrable a μ) (hu : Continuous u) (hs : HasCompactSupport u)
    (l : ℝ) (i k : Fin 3) (ξ : Space) :
    backwardDivergenceCommutator μ a l i k u ξ =
      backwardBracketMultiplier l (backwardDivergenceFourier μ a i k u) ξ -
        backwardDivergenceFourier μ a i k (backwardBracketMultiplier l u) ξ := by
  have h := backward_fourier_shift_commutator
    (m := fun η ↦ ((japaneseBracket η ^ l : ℝ) : ℂ))
    (p := fun x y ↦ -(backwardDerivativeSymbol i x * backwardDerivativeSymbol k y))
    ha hu hs (Complex.continuous_ofReal.comp (continuous_japaneseBracket_rpow l))
    (fun _ ↦ (continuous_const.mul (continuous_backwardDerivativeSymbol k)).neg) ξ
  have hs' (x y : Space) :
      -(backwardDerivativeSymbol i x * backwardDerivativeSymbol k y) *
        (((japaneseBracket x ^ l : ℝ) : ℂ) - ((japaneseBracket y ^ l : ℝ) : ℂ)) =
        backwardDivergenceShift l x y i k := by
    rw [backward_divergence_shift_eq_derivative_product, backwardDerivativeSymbol,
      backwardDerivativeSymbol, Complex.ofReal_sub]
  unfold backwardDivergenceCommutator backwardDivergenceFourier backwardBracketMultiplier
  simpa only [hs'] using h

/-- The extra output bracket multiplies the same difference of compositions on
compact Fourier tests. -/
theorem japaneseBracket_smul_backward_transport_commutator_eq {μ : Measure Space}
    {a u : Space → ℂ} (ha : Integrable a μ) (hu : Continuous u) (hs : HasCompactSupport u)
    (l : ℝ) (i : Fin 3) (ξ : Space) :
    japaneseBracket ξ • backwardTransportCommutator μ a l i u ξ =
      japaneseBracket ξ • (backwardBracketMultiplier l (backwardTransportFourier μ a i u) ξ -
        backwardTransportFourier μ a i (backwardBracketMultiplier l u) ξ) :=
  congrArg (fun v : ℂ ↦ japaneseBracket ξ • v)
    (backward_transport_commutator_eq ha hu hs l i ξ)

/-- The convolution on Fourier profiles corresponding to a coefficient acting
by multiplication. -/
@[expose] noncomputable def backwardCoefficientFourier (μ : Measure Space)
    (a u : Space → ℂ) (ξ : Space) : ℂ :=
  ∫ z, a z * u (ξ - z) ∂μ

/-- The skew transport operator is the average of the two compositions of a
coordinate derivative and a coefficient multiplication. -/
theorem backward_transport_fourier_eq {μ : Measure Space} {a u : Space → ℂ}
    (ha : Integrable a μ) (hu : Continuous u) (hs : HasCompactSupport u)
    (i : Fin 3) (ξ : Space) :
    backwardTransportFourier μ a i u ξ =
      (backwardDerivativeSymbol i ξ * backwardCoefficientFourier μ a u ξ +
        backwardCoefficientFourier μ a (fun η ↦ backwardDerivativeSymbol i η * u η) ξ) / 2 := by
  have h₁ : Integrable (fun z ↦ backwardDerivativeSymbol i ξ * (a z * u (ξ - z))) μ :=
    integrable_backward_fourier_shift_integrand
      (p := fun x _ ↦ backwardDerivativeSymbol i x) ha hu hs ξ continuous_const
  have hs' : HasCompactSupport (backwardDerivativeSymbol i * u) := hs.mul_left
  have h₂ : Integrable (fun z ↦ a z * (backwardDerivativeSymbol i (ξ - z) * u (ξ - z))) μ := by
    simpa only [one_mul, Pi.mul_apply] using
      integrable_backward_fourier_shift_integrand (p := fun _ _ ↦ 1)
        ha ((continuous_backwardDerivativeSymbol i).mul hu) hs' ξ continuous_const
  rw [backwardTransportFourier, backwardFourierShift]
  simp only [backwardCoefficientFourier, div_eq_mul_inv]
  rw [← integral_const_mul, ← integral_add h₁ h₂, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- Negative divergence form is the negative of the composition of an input
derivative, the coefficient multiplication, and an output derivative. -/
theorem backward_divergence_fourier_eq {μ : Measure Space} {a u : Space → ℂ}
    (i k : Fin 3) (ξ : Space) :
    backwardDivergenceFourier μ a i k u ξ =
      -(backwardDerivativeSymbol i ξ *
        backwardCoefficientFourier μ a (fun η ↦ backwardDerivativeSymbol k η * u η) ξ) := by
  rw [backwardDivergenceFourier, backwardFourierShift, backwardCoefficientFourier,
    ← integral_const_mul, ← integral_neg]
  exact integral_congr_ae (.of_forall fun z ↦ by ring)

/-- A constant spatial coefficient has only a zero shift. Its transport and
divergence commutators both vanish. -/
theorem backward_commutators_dirac_zero (a u : Space → ℂ) (l : ℝ) (i k : Fin 3) (ξ : Space) :
    backwardTransportCommutator (Measure.dirac 0) a l i u ξ = 0 ∧
      backwardDivergenceCommutator (Measure.dirac 0) a l i k u ξ = 0 := by
  simp only [backwardTransportCommutator, backwardDivergenceCommutator, backwardFourierShift,
    integral_dirac, sub_zero, backwardTransportShift, backwardDivergenceShift, sub_self,
    Complex.ofReal_zero, mul_zero, zero_mul, and_self]

private theorem memLp_backward_component_sum {ι : Type*} (s : Finset ι)
    {f : ι → Space → ℂ} {m : ι → ℝ} {N : ℝ}
    (h : ∀ i ∈ s, MemLp (f i) 2 volume ∧ lpNorm (f i) 2 volume ≤ (96 * m i) * N) :
    MemLp (∑ i ∈ s, f i) 2 volume ∧
      lpNorm (∑ i ∈ s, f i) 2 volume ≤ (96 * ∑ i ∈ s, m i) * N := by
  refine ⟨memLp_finsetSum' s (fun i hi ↦ (h i hi).1), ?_⟩
  calc
    _ ≤ ∑ i ∈ s, lpNorm (f i) 2 volume :=
      lpNorm_sum_le (fun i hi ↦ (h i hi).1) (by norm_num)
    _ ≤ ∑ i ∈ s, (96 * m i) * N := Finset.sum_le_sum (fun i hi ↦ (h i hi).2)
    _ = _ := by rw [Finset.mul_sum, Finset.sum_mul]

/-- The full spatial commutator remainders in the two backward equations,
with their signs in those equations. The first output already carries its H¹
bracket. Each coefficient enters through its absolute sixth moment. -/
theorem memLp_backward_commutator_remainders {μ : Measure Space} [SFinite μ]
    {B : Fin 3 → Space → ℂ} {b : (Fin 3 × Fin 3) → Space → ℂ} {u v : Space → ℂ}
    (hB : ∀ i, AEStronglyMeasurable (B i) μ) (hb : ∀ ik, AEStronglyMeasurable (b ik) μ)
    (hBm : ∀ i, Integrable (fun z ↦ japaneseBracket z ^ (6 : ℕ) * ‖B i z‖) μ)
    (hbm : ∀ ik, Integrable (fun z ↦ japaneseBracket z ^ (6 : ℕ) * ‖b ik z‖) μ)
    (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4)
    (hu : MemLp (fun η ↦ japaneseBracket η ^ (j : ℝ) • u η) 2 volume)
    (hv : MemLp (fun η ↦ japaneseBracket η ^ ((j : ℝ) - 1) • v η) 2 volume) :
    let l : ℝ := (j : ℝ) - 1
    let r₁ := -(∑ i, (fun ξ ↦ japaneseBracket ξ • backwardTransportCommutator μ (B i) l i u ξ))
    let r₂ := -(∑ i, backwardTransportCommutator μ (B i) l i v) -
      ∑ ik, backwardDivergenceCommutator μ (b ik) l ik.1 ik.2 u
    let CB := 96 * ∑ i, backwardCoefficientMoment μ (B i)
    let Cb := 96 * ∑ ik, backwardCoefficientMoment μ (b ik)
    let Nu := lpNorm (fun η ↦ japaneseBracket η ^ (j : ℝ) • u η) 2 volume
    let Nv := lpNorm (fun η ↦ japaneseBracket η ^ l • v η) 2 volume
    MemLp r₁ 2 volume ∧ MemLp r₂ 2 volume ∧
      lpNorm r₁ 2 volume + lpNorm r₂ 2 volume ≤ CB * Nu + (CB * Nv + Cb * Nu) := by
  dsimp only
  have huT := memLp_backward_component_sum Finset.univ (fun i _ ↦
    memLp_japaneseBracket_smul_backward_transport_commutator (hB i) (hBm i) j hj₀ hj₁ i hu)
  have hvT := memLp_backward_component_sum Finset.univ (fun i _ ↦
    memLp_backward_transport_commutator (hB i) (hBm i) j hj₀ hj₁ i hv)
  have huM := memLp_backward_component_sum Finset.univ (fun ik _ ↦
    memLp_backward_divergence_commutator (hb ik) (hbm ik) j hj₀ hj₁ ik.1 ik.2 hu)
  refine ⟨huT.1.neg, hvT.1.neg.sub huM.1, ?_⟩
  refine add_le_add ?_ ((lpNorm_sub_le hvT.1.neg (by norm_num)).trans ?_)
  · simpa only [lpNorm_neg] using huT.2
  · simpa only [lpNorm_neg] using add_le_add hvT.2 huM.2

end NLW
