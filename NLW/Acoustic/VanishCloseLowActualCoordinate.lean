module

public import NLW.Acoustic.VanishCloseLowActualTransform
public import NLW.Acoustic.VanishCloseLowActualRoot

import all NLW.Acoustic.VanishCloseLowActualDilated
import all NLW.Acoustic.VanishCloseLowActualLinear
import all NLW.Acoustic.VanishCloseLowActualSymbol
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Operators with coefficients and coordinates

Lemma 8.7. The operator of a function of the frequency is a multiplication on the Fourier side, the
operator of a function of the position is a multiplication in the position, and a coordinate of the
frequency in the symbol is the half sum of its two actions.

* `vanishCloseLowActualSymbolOp_multiplier`: functions of the frequency.
* `vanishCloseLowActualSymbolOp_coefficient`: functions of the position.
* `vanishCloseLowActualSymbolOp_coordinate`: a coordinate of the frequency.
* `vanishCloseLowActualSymbolOp_sum`: finite sums of symbols.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "𝓟" => physicalCarrierAngularProfile
local notation "c₃" => (Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))

variable {K : Set Space} {y₀ : Space} {j M : ℝ}

section Symbols

/-- A function of the time and of the position is a symbol of order zero. -/
theorem vanishCloseLowActualSymbol_coefficient {a : ℝ → Space → ℝ} {D : ℝ}
    (h : VanishCloseLowActualField K y₀ D a) :
    VanishCloseLowActualSymbol K y₀ 0 D fun t y _ ↦ (a t y : ℂ) := by
  have hs (t : ℝ) : ContDiff ℝ ∞ fun y ↦ (a t y : ℂ) := Complex.ofRealCLM.contDiff.comp (h.smooth t)
  refine ⟨fun t ↦ (hs t).comp contDiff_fst, ?_, fun t y hy ↦ ?_, fun t n hn y ξ ↦ ?_⟩
  · exact Complex.measurable_ofReal.comp
      (h.measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  · funext ξ
    rw [h.exterior t y hy]
  · rw [Real.rpow_zero, mul_one]
    refine (norm_iteratedFDeriv_comp_clm_le (hs t) (ContinuousLinearMap.fst ℝ Space Space)
      (ContinuousLinearMap.norm_fst_le _ _ _) n _).trans ?_
    have h₁ := Complex.ofRealLI.norm_iteratedFDeriv_comp_left (f := a t) (x := y) (n := ∞)
      (h.smooth t).contDiffAt (i := n) (by exact_mod_cast le_top)
    exact h₁.le.trans (h.jets t n hn y)

/-- A coordinate of the frequency is a symbol of order one. -/
theorem exists_vanishCloseLowActualSymbol_coordinate (K : Set Space) (y₀ : Space) (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ VanishCloseLowActualSymbol K y₀ 1 C fun _ _ ξ ↦ (ξ i : ℂ) := by
  obtain ⟨C, hC₀, hC⟩ := exists_lowActual_linear_symbol K y₀ ‖(EuclideanSpace.single i 1 : Space)‖
  refine ⟨C, hC₀, ?_⟩
  have h := hC (F := fun _ _ ↦ EuclideanSpace.single i 1) ⟨fun _ ↦ contDiff_const, measurable_const,
    fun _ _ _ ↦ rfl, fun t n _ y ↦ ?_⟩
  · simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using h
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]
      exact norm_nonneg _

end Symbols

section Operators

/-- The operator of a function of the frequency. -/
theorem vanishCloseLowActualSymbolOp_multiplier (y₀ : Space) (m : ℝ → Space → ℂ) (u : FT → ℂ)
    (x : FT) : Op y₀ (fun t _ ξ ↦ m t ξ) u x = m x.1 x.2 * u x := by
  let F (z : Space) : ℂ := vanishCloseLowActualAmp y₀ (fun _ ξ ↦ m x.1 ξ) z (x.2 - (1 / 2 : ℝ) • z) *
    u (x.1, x.2 - z)
  have h₀ : F 0 = m x.1 x.2 * u x := by
    simp [F, vanishCloseLowActualAmp, highSignedShiftAmplitude, signedAtomShiftAmplitude,
      japaneseBracket]
  have h₁ : F =ᵐ[radianShiftMeasure.withDensity fun z ↦ signedShiftWeight z] 0 := by
    refine (withDensity_absolutelyContinuous _ _).ae_eq (signed_radian_ne_zero_ae.mono fun z hz ↦ ?_)
    simp [F, vanishCloseLowActualAmp, highSignedShiftAmplitude, signedAtomShiftAmplitude, hz,
      windowSpatialFourier, Real.fourier_eq']
  change ∫ z, F z ∂ν₀ = _
  rw [highSignedShiftMeasure, integral_add_measure (integrable_dirac eNorm_lt_top)
    ((integrable_congr h₁).2 (integrable_zero _ _ _)), integral_dirac, integral_congr_ae h₁, h₀]
  simp

private theorem fourier_shift {a : Space → ℂ} (ha : Integrable a ν₀) {f : Space → ℂ}
    (hf : Integrable f) (ξ : Space) :
    ∫ z, a z * 𝓕 f ((2 * Real.pi)⁻¹ • (ξ - z)) ∂ν₀ =
      𝓕 (fun y ↦ (∫ z, radianPhase y z * a z ∂ν₀) * f y) ((2 * Real.pi)⁻¹ • ξ) := by
  have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  let e : Space ≃ᵐ Space :=
    (Homeomorph.smulOfNeZero (α := Space) (2 * Real.pi)⁻¹ (inv_ne_zero hπ)).toMeasurableEquiv
  have he (z : Space) : e z = (2 * Real.pi)⁻¹ • z := rfl
  let b (z : Space) : ℂ := a ((2 * Real.pi) • z)
  have hb (z : Space) : b (e z) = a z := by
    simp only [b, he, smul_inv_smul₀ hπ]
  have hbi : Integrable b (Measure.map e ν₀) := by
    refine (integrable_map_equiv e b).2 (ha.congr (.of_forall fun z ↦ (hb z).symm))
  have h := fourier_mul_phase_integral hbi hf ((2 * Real.pi)⁻¹ • ξ)
  rw [integral_map_equiv] at h
  simp only [integral_map_equiv, hb] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact integral_congr_ae (.of_forall fun z ↦ by simp only [he, smul_sub])
  · refine congrArg (fun f : Space → ℂ ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ)) (funext fun y ↦ ?_)
    refine congrArg (· * f y) (integral_congr_ae (.of_forall fun z ↦ ?_))
    refine congrArg (· * a z) ?_
    simp only [phase, radianPhase, he, inner_smul_right]
    rw [← mul_assoc, mul_inv_cancel₀ hπ, one_mul]

/-- The operator of a function of the position acts on the transform of a field as the
multiplication of the field. -/
theorem vanishCloseLowActualSymbolOp_coefficient (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    {a : ℝ → Space → ℂ} (ha : VanishCloseLowActualSymbol K y₀ 0 M fun t y _ ↦ a t y) {u : CT → ℂ}
    (hu : Continuous u) (hc : HasCompactSupport u) (x : FT) :
    Op y₀ (fun t y _ ↦ a t y) (𝓟 u) x = 𝓟 (fun y ↦ a y.1 (WithLp.toLp 2 y.2) * u y) x := by
  obtain ⟨D, hD₀, hD⟩ := exists_lowActual_family hK hy₀ (j := 0) ha.nonneg
  have hf := hD _ ha
  let A (z : Space) : ℂ := vanishCloseLowActualAmp y₀ (fun y _ ↦ a x.1 y) z 0
  have hAe (z ξ : Space) : vanishCloseLowActualAmp y₀ (fun y _ ↦ a x.1 y) z ξ = A z := by
    simp only [A, vanishCloseLowActualAmp, highSignedShiftAmplitude, signedAtomShiftAmplitude,
      windowSpatialFourier]
  have hAi : Integrable A ν₀ := by
    refine (integrable_const D).mono' ((hf.slice x.1).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    simpa only [Real.rpow_zero, mul_one] using hf.norm_le x.1 z 0
  have hA (y : Space) : ∫ z, radianPhase y z * A z ∂ν₀ = a x.1 y := ha.symbol hK x.1 y 0
  have hs : Continuous (u ∘ scalarSliceMap x.1) := hu.comp (contDiff_scalarSliceMap x.1).continuous
  have h := fourier_shift hAi (hs.integrable_of_hasCompactSupport
    (isCompactSupport_scalarSlice hc x.1)) x.2
  simp only [hA] at h
  change ∫ z, vanishCloseLowActualAmp y₀ (fun y _ ↦ a x.1 y) z (x.2 - (1 / 2 : ℝ) • z) *
    (c₃ • scalarSpatialFourier u (x.1, (2 * Real.pi)⁻¹ • (x.2 - z))) ∂ν₀ =
      c₃ • 𝓕 (fun y ↦ a x.1 y * (u ∘ scalarSliceMap x.1) y) ((2 * Real.pi)⁻¹ • x.2)
  rw [← h, Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [hAe, Complex.real_smul, scalarSpatialFourier]
  ring

/-- A coordinate of the frequency in the symbol is the half sum of the multiplications by the
coordinate before and after the operator. -/
theorem vanishCloseLowActualSymbolOp_coordinate (hK : IsCompact K) (hy₀ : y₀ ∉ K) {s : Sym}
    (hs : VanishCloseLowActualSymbol K y₀ j M s) (hj : |j| ≤ 8) {u : FT → ℂ}
    (hu : VanishCloseLowActualDecay u) (i : Fin 3) (x : FT) :
    Op y₀ (fun t y ξ ↦ (ξ i : ℂ) * s t y ξ) u x =
      (1 / 2) * ((x.2 i : ℂ) * Op y₀ s u x + Op y₀ s (fun x ↦ (x.2 i : ℂ) * u x) x) := by
  obtain ⟨_, _, hD⟩ := exists_lowActual_family hK hy₀ (j := j) hs.nonneg
  have hm : Measurable fun x : FT ↦ (x.2 i : ℂ) := by fun_prop
  have hv : VanishCloseLowActualBounded fun x ↦ (x.2 i : ℂ) * u x := by
    refine ⟨hm.mul hu.measurable, fun t ↦ ?_⟩
    obtain ⟨B, hB⟩ := hu.bound t
    refine ⟨B, fun ξ ↦ ?_⟩
    rw [norm_mul, Complex.norm_real]
    refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans (hB ξ)
    have h₁ := one_le_japaneseBracket ξ
    exact ((PiLp.norm_apply_le ξ i).trans (norm_le_japaneseBracket ξ)).trans
      (le_self_pow₀ h₁ (by norm_num))
  have h₁ := integrable_vanishCloseLowActualOp (hD s hs) hj hu.bounded x
  have h₂ := integrable_vanishCloseLowActualOp (hD s hs) hj hv x
  rw [vanishCloseLowActualSymbolOp, vanishCloseLowActualOp, weylFourierOp, vanishCloseLowActualSymbolOp,
    vanishCloseLowActualOp, weylFourierOp, vanishCloseLowActualSymbolOp, vanishCloseLowActualOp,
    weylFourierOp, ← integral_const_mul, ← integral_add (h₁.const_mul _) h₂, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have h₃ : vanishCloseLowActualAmp y₀ (fun y ξ ↦ (ξ i : ℂ) * s x.1 y ξ) z (x.2 - (1 / 2 : ℝ) • z) =
      ((x.2 - (1 / 2 : ℝ) • z) i : ℂ) * vanishCloseLowActualAmp y₀ (s x.1) z (x.2 - (1 / 2 : ℝ) • z) :=
    vanishCloseLowActualAmp_smul y₀ (((x.2 - (1 / 2 : ℝ) • z) i : ℝ) : ℂ) (s x.1) z _
  dsimp only
  rw [h₃]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Finite sums of symbols of the same order. -/
theorem vanishCloseLowActualSymbolOp_sum (hK : IsCompact K) (hy₀ : y₀ ∉ K) {I : Type*} (S : Finset I)
    {s : I → Sym} (hs : ∀ i, ∃ M, VanishCloseLowActualSymbol K y₀ j M (s i)) (hj : |j| ≤ 8)
    {u : FT → ℂ} (hu : VanishCloseLowActualBounded u) (x : FT) :
    (∃ M, VanishCloseLowActualSymbol K y₀ j M fun t y ξ ↦ ∑ i ∈ S, s i t y ξ) ∧
      Op y₀ (fun t y ξ ↦ ∑ i ∈ S, s i t y ξ) u x = ∑ i ∈ S, Op y₀ (s i) u x := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h₀ : VanishCloseLowActualSymbol K y₀ j 0 fun _ _ _ ↦ 0 := by
      refine ⟨fun _ ↦ contDiff_const, measurable_const, fun _ _ _ ↦ rfl, fun t n _ y ξ ↦ ?_⟩
      simp
    refine ⟨⟨0, by simpa only [Finset.sum_empty] using h₀⟩, ?_⟩
    simp only [Finset.sum_empty]
    exact (vanishCloseLowActualSymbolOp_multiplier y₀ (fun _ _ ↦ 0) u x).trans (zero_mul _)
  | insert i S hi ih =>
    obtain ⟨⟨M, hM⟩, he⟩ := ih
    obtain ⟨M', hM'⟩ := hs i
    simp only [Finset.sum_insert hi]
    refine ⟨⟨_, hM'.add hM⟩, ?_⟩
    rw [← he]
    exact vanishCloseLowActualOp_amp_add hM' hM hK hy₀ hj hj hu x

end Operators

end NLW
