module

public import NLW.Scalar.JoinCycleBracket
public import NLW.Scalar.JoinTruncationBracket

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical joining commutators in Mathlib cycles

The multiplier is the unscaled joining symbol used in the backward source.
Each spatial derivative contributes a factor of `2π` to the coefficient
profile of the convolution.
-/

public section

namespace NLW

open MeasureTheory
open scoped FourierTransform LineDeriv SchwartzMap

local notation "B" => ContinuousLinearMap.mul ℂ ℂ

/-- The number of spatial derivatives in the monomial. -/
@[expose] def JoinSpatialMonomial.order : JoinSpatialMonomial → ℕ
  | .zero => 0
  | .first _ => 1
  | .second _ _ => 2

/-- The coefficient profile for a spatial monomial in the cycles shift integral.
The differential symbol retains one factor of `iξ_j` per derivative. -/
@[expose] noncomputable def JoinSpatialMonomial.cyclesCoefficient
    (d : JoinSpatialMonomial) (c : 𝓢(Space, ℂ)) (z : Space) : ℂ :=
  (2 * Real.pi : ℝ) ^ d.order • 𝓕 c z

private theorem fourier_pairing_monomial (d : JoinSpatialMonomial)
    (c v : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (SchwartzMap.pairing B c (d.apply v)) ξ =
      complexConvolution (d.cyclesCoefficient c) (fun η ↦ d.symbol η * 𝓕 v η) ξ := by
  rw [SchwartzMap.fourier_coe, show (↑(SchwartzMap.pairing B c (d.apply v)) : Space → ℂ) =
    (fun x ↦ c x * d.apply v x) from
      funext (SchwartzMap.pairing_apply_apply B c (d.apply v))]
  have hshift :
      backwardFourierShift volume (d.cyclesCoefficient c) (fun _ ↦ d.symbol)
        (𝓕 (v : Space → ℂ)) ξ =
      complexConvolution (d.cyclesCoefficient c) (fun η ↦ d.symbol η * 𝓕 v η) ξ := by
    rw [backwardFourierShift, complexConvolution]
    apply integral_congr_ae
    exact .of_forall fun z ↦ by rw [← SchwartzMap.fourier_coe]; ring
  rw [← hshift]
  cases d with
  | zero =>
    change _ = backwardFourierShift volume (fun z ↦ (2 * Real.pi : ℝ) ^ (0 : ℕ) • 𝓕 c z)
      (fun _ _ ↦ 1) (𝓕 (v : Space → ℂ)) ξ
    simpa only [JoinSpatialMonomial.apply, pow_zero, one_smul, SchwartzMap.fourier_coe] using fourier_schwartz_mul_eq_backwardFourierShift c v ξ
  | first i =>
    change _ = backwardFourierShift volume (fun z ↦ (2 * Real.pi : ℝ) ^ (1 : ℕ) • 𝓕 c z)
      (fun _ η ↦ Complex.I * (η i : ℂ)) (𝓕 (v : Space → ℂ)) ξ
    simpa only [JoinSpatialMonomial.apply, pow_one] using
      fourier_schwartz_mul_coord_deriv_eq_backwardFourierShift c v i ξ
  | second i k =>
    exact fourier_schwartz_mul_coord_deriv_coord_deriv_eq_backwardFourierShift c v i k ξ

private theorem fourier_kernel_apply (k v : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (SchwartzMap.convolution B k v) ξ = 𝓕 k ξ * 𝓕 v ξ := by
  rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  rfl

/-- The cycles transform of the physical bracket with a Schwartz convolution
kernel, for the constant, first-coordinate, and mixed second-coordinate monomials.
Equal indices in the second-order monomial are also allowed. -/
theorem fourier_joinKernelSpatialBracket_cycles (d : JoinSpatialMonomial)
    (k c u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (joinKernelSpatialBracket d k c u) ξ =
      complexConvolution (d.cyclesCoefficient c)
        (fun η ↦ d.symbol η * (𝓕 k η * 𝓕 u η)) ξ -
      𝓕 k ξ * complexConvolution (d.cyclesCoefficient c) (fun η ↦ d.symbol η * 𝓕 u η) ξ := by
  unfold joinKernelSpatialBracket
  dsimp only
  rw [FourierTransform.fourier_sub, sub_apply, fourier_kernel_apply,
    fourier_pairing_monomial, fourier_pairing_monomial]
  simp only [fourier_kernel_apply]

private theorem convolution_eq_fourierMultiplier_of_symbol
    (k u : 𝓢(Space, ℂ)) {m : Space → ℂ} (hm : (↑(𝓕 k : 𝓢(Space, ℂ)) : Space → ℂ) = m) :
    SchwartzMap.convolution B k u = SchwartzMap.fourierMultiplierCLM ℂ m u := by
  have hg : m.HasTemperateGrowth := hm ▸ (𝓕 k).hasTemperateGrowth
  apply (FourierTransform.fourierInv_fourier_eq (F := 𝓢(Space, ℂ))
    (SchwartzMap.convolution B k u)).symm.trans
  rw [SchwartzMap.fourierMultiplierCLM_apply]
  congr 1
  ext ξ
  rw [fourier_kernel_apply, SchwartzMap.smulLeftCLM_apply_apply hg]
  exact congrArg (fun z : ℂ ↦ z * 𝓕 u ξ) (congrFun hm ξ)

/-- Convolution by the uncut physical kernel is the Mathlib cycles multiplier
with the unscaled joining symbol. -/
theorem convolution_fourierInv_joinSymbol_cycles {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) (u : 𝓢(Space, ℂ)) :
    SchwartzMap.convolution B (𝓕⁻ (joinSymbolSchwartz h δ a hh ha)) u =
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (joinSymbol h δ (a, ξ) : ℂ)) u := by
  apply convolution_eq_fourierMultiplier_of_symbol
  rw [FourierTransform.fourier_fourierInv_eq]
  exact funext (joinSymbolSchwartz_apply h δ a hh ha)

/-- At a fixed time, the physical commutator with the uncut join kernel
has exactly the cycles convolution in `JoinSplit`. -/
theorem fourier_joinKernelSpatialBracket_joinSymbol_cycles {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (c u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (joinKernelSpatialBracket d (𝓕⁻ (joinSymbolSchwartz h δ a hh ha)) c u) ξ =
      joinSpatialCommutator h δ a (fun z ↦ d.cyclesCoefficient c z.2)
        (fun z ↦ 𝓕 u z.2) d.symbol ξ := by
  rw [fourier_joinKernelSpatialBracket_cycles, FourierTransform.fourier_fourierInv_eq]
  simp only [joinSpatialCommutator, joinSymbolSchwartz_apply]

/-- The physical commutator with the uncut join kernel is the sum of
the comparable-frequency and far-frequency shifts from `JoinSplit`. -/
theorem ae_fourier_joinKernelSpatialBracket_joinSymbol_cycles_split {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (c u : 𝓢(Space, ℂ)) :
    ∀ᵐ ξ : Space,
      𝓕 (joinKernelSpatialBracket d (𝓕⁻ (joinSymbolSchwartz h δ a hh ha)) c u) ξ =
      backwardFourierShift volume (d.cyclesCoefficient c) (joinNearShift h δ a d.symbol)
        (𝓕 (u : Space → ℂ)) ξ +
      joinFarCommutator h δ (fun z ↦ d.cyclesCoefficient c z.2)
        (fun z ↦ 𝓕 u z.2) (fun _ _ ↦ d.symbol) (a, ξ) := by
  have hp : Measurable d.symbol := by
    cases d with
    | zero => exact measurable_const
    | first i => exact (measurable_join_spatial_derivative_symbols i i).1
    | second i k => exact (measurable_join_spatial_derivative_symbols i k).2
  have hp_le (η : Space) : ‖d.symbol η‖ ≤ (1 : ℝ) * japaneseBracket η ^ d.order := by
    rw [one_mul]
    cases d with
    | zero => simp [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order]
    | first i => simpa only [JoinSpatialMonomial.symbol, JoinSpatialMonomial.order, pow_one] using
        (norm_join_spatial_derivative_symbols_le η i i).1
    | second i k => exact (norm_join_spatial_derivative_symbols_le η i k).2
  have hc : AEStronglyMeasurable (d.cyclesCoefficient c) volume :=
    ((𝓕 c).continuous.const_smul ((2 * Real.pi : ℝ) ^ d.order)).aestronglyMeasurable
  have hu : MemLp (fun η : Space ↦ (japaneseBracket η ^ (0 : ℕ))⁻¹ • 𝓕 u η) 2 volume := by
    simpa only [pow_zero, inv_one, one_smul] using (𝓕 u).memLp 2 (by norm_num) volume
  filter_upwards [ae_join_spatial_commutator_split (h := h) (δ := δ) (a := a)
    (c := fun z ↦ d.cyclesCoefficient c z.2) (u := fun z ↦ 𝓕 u z.2)
    zero_le_one hp hc hp_le (integrable_join_cycles_schwartz_coeff_moment c d.order d.order) hu]
    with ξ hξ
  rw [fourier_joinKernelSpatialBracket_joinSymbol_cycles hh ha, hξ, SchwartzMap.fourier_coe]

/-- The cycles symbol of the spatially truncated physical kernel is the
unscaled joining symbol plus the error from `JoinError`. -/
theorem fourier_joinPhysicalKernel_joinSymbol_cycles {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) (χ : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (joinPhysicalKernel χ (joinSymbolSchwartz h δ a hh ha)) ξ =
      (joinSymbol h δ (a, ξ) : ℂ) + joinError χ h δ a ξ := by
  rw [fourier_joinPhysicalKernel, SchwartzMap.convolution_apply, ← complexConvolution_eq]
  simp only [joinError]
  have hp : (↑(joinSymbolSchwartz h δ a hh ha) : Space → ℂ) =
      (fun η ↦ (joinSymbol h δ (a, η) : ℂ)) :=
    funext (joinSymbolSchwartz_apply h δ a hh ha)
  rw [hp]
  ring

/-- The truncated kernel acts by the same sum of the unscaled symbol and
its truncation error on every Schwartz input. -/
theorem convolution_joinPhysicalKernel_joinSymbol_cycles {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) (χ u : 𝓢(Space, ℂ)) :
    SchwartzMap.convolution B (joinPhysicalKernel χ (joinSymbolSchwartz h δ a hh ha)) u =
      SchwartzMap.fourierMultiplierCLM ℂ (fun ξ ↦ (joinSymbol h δ (a, ξ) : ℂ) + joinError χ h δ a ξ) u :=
  convolution_eq_fourierMultiplier_of_symbol _ _
    (funext (fourier_joinPhysicalKernel_joinSymbol_cycles hh ha χ))

/-- The Fourier transform of the difference between the truncated and
untruncated physical kernels is exactly the joining error. -/
theorem fourier_joinPhysicalKernel_sub_fourierInv_joinSymbol_cycles {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹) (χ : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (joinPhysicalKernel χ (joinSymbolSchwartz h δ a hh ha) -
        𝓕⁻ (joinSymbolSchwartz h δ a hh ha)) ξ = joinError χ h δ a ξ := by
  rw [FourierTransform.fourier_sub, sub_apply,
    fourier_joinPhysicalKernel_joinSymbol_cycles hh ha, FourierTransform.fourier_fourierInv_eq,
    joinSymbolSchwartz_apply, add_sub_cancel_left]

/-- The physical bracket with the truncated kernel has the exact cycles
commutator for the unscaled symbol plus the Fourier truncation bracket. -/
theorem fourier_joinKernelSpatialBracket_truncated_cycles {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (χ c u : 𝓢(Space, ℂ)) (ξ : Space) :
    𝓕 (joinKernelSpatialBracket d (joinPhysicalKernel χ (joinSymbolSchwartz h δ a hh ha)) c u) ξ =
      joinSpatialCommutator h δ a (fun z ↦ d.cyclesCoefficient c z.2)
        (fun z ↦ 𝓕 u z.2) d.symbol ξ +
      joinTruncationBracket (fun z ↦ joinError χ h δ z.1 z.2)
        (fun z ↦ d.cyclesCoefficient c z.2) (fun z ↦ d.symbol z.2)
        (fun z ↦ 𝓕 u z.2) (a, ξ) := by
  let p := joinSymbolSchwartz h δ a hh ha
  let k := joinPhysicalKernel χ p
  have hsplit : joinKernelSpatialBracket d k c u =
      joinKernelSpatialBracket d (𝓕⁻ p) c u + joinKernelSpatialBracket d (k - 𝓕⁻ p) c u := by
    rw [joinKernelSpatialBracket_sub_kernel, add_sub_cancel]
  change 𝓕 (joinKernelSpatialBracket d k c u) ξ = _
  rw [hsplit, FourierTransform.fourier_add, add_apply,
    fourier_joinKernelSpatialBracket_joinSymbol_cycles hh ha, fourier_joinKernelSpatialBracket_cycles]
  simp only [k, p, fourier_joinPhysicalKernel_sub_fourierInv_joinSymbol_cycles hh ha,
    joinTruncationBracket, mul_left_comm]

/-- The Fourier transform of the truncated physical commutator decomposes
into the two shifts for the uncut symbol and the exact truncation bracket. -/
theorem ae_fourier_joinKernelSpatialBracket_truncated_cycles_split {h δ a : ℝ} (hh : 0 < h)
    (ha : 0 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (d : JoinSpatialMonomial) (χ c u : 𝓢(Space, ℂ)) :
    ∀ᵐ ξ : Space,
      𝓕 (joinKernelSpatialBracket d (joinPhysicalKernel χ (joinSymbolSchwartz h δ a hh ha)) c u) ξ =
      (backwardFourierShift volume (d.cyclesCoefficient c) (joinNearShift h δ a d.symbol)
        (𝓕 (u : Space → ℂ)) ξ +
      joinFarCommutator h δ (fun z ↦ d.cyclesCoefficient c z.2)
        (fun z ↦ 𝓕 u z.2) (fun _ _ ↦ d.symbol) (a, ξ)) +
      joinTruncationBracket (fun z ↦ joinError χ h δ z.1 z.2)
        (fun z ↦ d.cyclesCoefficient c z.2) (fun z ↦ d.symbol z.2)
        (fun z ↦ 𝓕 u z.2) (a, ξ) := by
  filter_upwards [ae_fourier_joinKernelSpatialBracket_joinSymbol_cycles_split hh ha d c u]
    with ξ hξ
  rw [fourier_joinKernelSpatialBracket_truncated_cycles hh ha,
    ← fourier_joinKernelSpatialBracket_joinSymbol_cycles hh ha, hξ]

end NLW
