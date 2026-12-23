module

public import NLW.Scalar.TerminalAlgebra
public import NLW.Scalar.AbsoluteConvolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ContDiff.Basic

import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalPotential
import NLW.Scalar.WeylBound
import NLW.Scalar.WeightedProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Spatial cutoff and joined field tails

A fixed spatial cutoff preserves each terminal Sobolev order. The rapid high
tail of the joined field follows from the high tail of the regular part and
the full terminal Sobolev bound of the backward part.
-/

public section

open Filter FourierTransform MeasureTheory Set
open scoped ENNReal ContDiff

namespace NLW

local notation "τ" => (fun b : ℝ ↦ volume.restrict (Ioi b))

variable {H : ℝ → ℝ} {b : ℝ} {n : ℕ}

private theorem cutoff_convolution_slice {c u : Space → ℂ} (hc : Measurable c)
    (hmoment : Integrable (fun η ↦ japaneseBracket η ^ n * ‖c η‖))
    (hu : MemLp (fun ξ ↦ japaneseBracket ξ ^ n • u ξ) 2 volume) :
    MemLp (fun ξ ↦ japaneseBracket ξ ^ n • complexConvolution c u ξ) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ n • complexConvolution c u ξ) 2 volume ≤
        ((2 : ℝ) ^ n * ∫ η, japaneseBracket η ^ n * ‖c η‖) *
          lpNorm (fun ξ ↦ japaneseBracket ξ ^ n • u ξ) 2 volume := by
  have hmoment' : Integrable (fun η ↦ ‖c η‖ * (2 * japaneseBracket η) ^ (n : ℝ)) := by
    simpa only [Real.rpow_natCast, mul_pow, mul_left_comm ‖c _‖, mul_comm ‖c _‖] using
      hmoment.const_mul ((2 : ℝ) ^ n)
  obtain ⟨_, hm, hn⟩ := memLp_weylShiftIntegral (μ := volume) (q := fun η _ ↦ c η)
    (A := fun η ↦ ‖c η‖) (n : ℝ) 0 (hc.comp measurable_fst)
    (.of_forall fun η x ↦ by rw [Real.rpow_zero, mul_one])
    (by simpa only [sub_zero, abs_zero, add_zero, Nat.abs_cast] using hmoment')
    (by simpa only [Real.rpow_natCast] using hu)
  refine ⟨?_, ?_⟩
  · simpa only [sub_zero, Real.rpow_natCast, weylShiftIntegral, complexConvolution] using hm
  · simpa only [sub_zero, abs_zero, add_zero, Nat.abs_cast, Real.rpow_natCast,
      weylShiftIntegral, complexConvolution, mul_pow, mul_left_comm ‖c _‖,
      mul_comm ‖c _‖, integral_const_mul] using hn

/-- The Fourier transform of a smooth compactly supported spatial cutoff
has a finite absolute Japanese-bracket moment at every natural order. -/
theorem integrable_bracket_pow_norm_fourier_of_hasCompactSupport {χ : Space → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (n : ℕ) :
    Integrable (fun η ↦ japaneseBracket η ^ n * ‖𝓕 χ η‖) := by
  let C := 𝓕 (hχc.toSchwartzMap hχ)
  have hC (η : Space) : C η = 𝓕 χ η := rfl
  have hbase := (C.integrable.norm.add (C.integrable_pow_mul volume n)).const_mul ((2 : ℝ) ^ n)
  refine hbase.mono' (((lipschitzWith_japaneseBracket.continuous.pow n).mul
    C.continuous.norm).aestronglyMeasurable.congr (Eventually.of_forall fun η ↦ by
      change japaneseBracket η ^ n * ‖C η‖ = japaneseBracket η ^ n * ‖𝓕 χ η‖
      rw [hC])) ?_
  refine Eventually.of_forall fun η ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos η).le _) (norm_nonneg _)),
    ← hC]
  have hη : japaneseBracket η ≤ 1 + ‖η‖ := sqrt_one_add_norm_sq_le η
  by_cases hsmall : ‖η‖ ≤ 1
  · have hpow := pow_le_pow_left₀ (japaneseBracket_pos η).le
      (hη.trans (by linarith only [hsmall] : 1 + ‖η‖ ≤ 2)) n
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg
        (pow_nonneg (norm_nonneg η) _) (norm_nonneg _))) (pow_nonneg (by norm_num) _))
  · have hpow := pow_le_pow_left₀ (japaneseBracket_pos η).le
      (hη.trans (by linarith only [le_of_not_ge hsmall] : 1 + ‖η‖ ≤ 2 * ‖η‖)) n
    rw [mul_pow] at hpow
    calc
      _ ≤ ((2 : ℝ) ^ n * ‖η‖ ^ n) * ‖C η‖ :=
        mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ n * (‖η‖ ^ n * ‖C η‖) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
        (pow_nonneg (by norm_num) _)

/-- Convolution by a fixed spatial cutoff profile with a finite moment of order n
preserves the full terminal decay at order n. The kernel is independent of time. -/
theorem scalarTailDecay.fixed_cutoff_convolution {c : Space → ℂ} {u : ℝ × Space → ℂ}
    (hu : scalarTailDecay H japaneseBracket n b volume u) (hH : Measurable H)
    (hH₀ : ∀ a, 0 < H a) (humeas : Measurable u) (hc : Measurable c)
    (hmoment : Integrable (fun η ↦ japaneseBracket η ^ n * ‖c η‖)) :
    scalarTailDecay H japaneseBracket n b volume
      (fun p ↦ complexConvolution c (fun ξ ↦ u (p.1, ξ)) p.2) := by
  intro m hm
  let g : ℝ × Space → ℂ := fun p ↦ complexConvolution c (fun ξ ↦ u (p.1, ξ)) p.2
  have hg : Measurable g :=
    measurable_complexConvolution (f := fun _ : ℝ ↦ c) (g := fun a ξ ↦ u (a, ξ))
      (hc.comp measurable_snd) humeas
  let w : ℝ → ℝ := fun a ↦ H a ^ (-m)
  have hw : Measurable w := hH.pow_const _
  have hwpos : ∀ᵐ a ∂τ b, 0 < w a :=
    Eventually.of_forall fun a ↦ Real.rpow_pos_of_pos (hH₀ a) _
  have hj : Measurable (fun p : ℝ × Space ↦ japaneseBracket p.2 ^ n) :=
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const _
  let C : ℝ := (2 : ℝ) ^ n * ∫ η, japaneseBracket η ^ n * ‖c η‖
  have hC : 0 ≤ C := mul_nonneg (pow_nonneg (by norm_num) _)
    (integral_nonneg fun η ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos η).le _) (norm_nonneg _))
  have hbound := memLp_two_prod_smul_and_lpNorm_le_of_slice (μ := τ b)
    (f := fun p ↦ japaneseBracket p.2 ^ n • u p)
    (g := fun p ↦ japaneseBracket p.2 ^ n • g p)
    (hj.smul humeas) (hj.smul hg) hw hw hwpos hwpos (K := C) (cost := fun _ ↦ C) hC
    (Eventually.of_forall fun a ↦ (mul_comm (w a) C).le)
    (by simpa only [w, smul_smul] using hu m hm)
    (Eventually.of_forall fun _ ha ↦ cutoff_convolution_slice hc hmoment ha)
  simpa only [w, g, smul_smul] using hbound.2.1

/-- A smooth compactly supported spatial cutoff preserves order-n terminal
decay by convolution with its Fourier transform. -/
theorem scalarTailDecay.smooth_cutoff_fourier {χ : Space → ℂ} {u : ℝ × Space → ℂ}
    (hu : scalarTailDecay H japaneseBracket n b volume u) (hH : Measurable H)
    (hH₀ : ∀ a, 0 < H a) (humeas : Measurable u)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    scalarTailDecay H japaneseBracket n b volume
      (fun p ↦ complexConvolution (𝓕 χ) (fun ξ ↦ u (p.1, ξ)) p.2) := by
  have hχFourier : Continuous (𝓕 χ) :=
    (𝓕 (hχc.toSchwartzMap hχ)).continuous
  exact hu.fixed_cutoff_convolution hH hH₀ humeas hχFourier.measurable
    (integrable_bracket_pow_norm_fourier_of_hasCompactSupport hχ hχc n)

/-- A sharp measurable frequency projection preserves terminal decay at the same order. -/
theorem scalarTailDecay.frequency_tail {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {freq : X → ℝ}
    {u : ℝ × X → E} (hu : scalarTailDecay H freq n b ν u)
    (hH : Measurable H) (hfreq : Measurable freq) (r : ℕ) :
    scalarTailDecay H freq n b ν (scalarFrequencyTail H freq r u) := by
  intro m hm
  let A : Set (ℝ × X) := {p | (H p.1 ^ r)⁻¹ ≤ freq p.2}
  have hA : MeasurableSet A := measurableSet_le
    ((hH.comp measurable_fst).pow_const r).inv (hfreq.comp measurable_snd)
  have heq : (fun p ↦ (H p.1 ^ (-m) * freq p.2 ^ n) • scalarFrequencyTail H freq r u p) =
      A.indicator (fun p ↦ (H p.1 ^ (-m) * freq p.2 ^ n) • u p) := by
    funext p
    change (H p.1 ^ (-m) * freq p.2 ^ n) • A.indicator u p = _
    by_cases hp : p ∈ A
    · simp only [indicator_of_mem hp]
    · simp only [indicator_of_notMem hp, smul_zero]
  rw [heq]
  exact (hu m hm).indicator hA.nullMeasurableSet

/-- The high tail of q = χ Pₛ w + χ z at λ ≥ H⁻² follows from the
regular-part estimate of all-join and terminal decay of the backward field.
Here regular represents the Fourier profile of χ Pₛ w. -/
theorem scalar_tail_decay_joined_field {c : Space → ℂ} {regular u : ℝ × Space → ℂ}
    (hH : Measurable H) (hH₀ : ∀ a, 0 < H a) (hu : Measurable u) (hc : Measurable c)
    (hmoment : Integrable (fun η ↦ japaneseBracket η ^ n * ‖c η‖))
    (hz : scalarTailDecay H japaneseBracket n b volume u)
    (hregular : scalarTailDecay H japaneseBracket n b volume
      (scalarFrequencyTail H japaneseBracket 2 regular)) :
    scalarTailDecay H japaneseBracket n b volume
      (scalarFrequencyTail H japaneseBracket 2
        (fun p ↦ regular p + complexConvolution c (fun ξ ↦ u (p.1, ξ)) p.2)) := by
  have hback := (hz.fixed_cutoff_convolution hH hH₀ hu hc hmoment).frequency_tail hH
    lipschitzWith_japaneseBracket.continuous.measurable 2
  refine (hregular.add hback).congr (Eventually.of_forall fun p ↦ ?_)
  simp only [scalarFrequencyTail, indicator_add]

/-- On a compact subset of the time half-line, continuity of the positive scale
allows the inverse scale weight to be removed. -/
theorem scalarTailDecay.memLp_restrict_compact {X E : Type*} [MeasurableSpace X]
    {ν : Measure X} [SFinite ν] [NormedAddCommGroup E] [NormedSpace ℝ E] {freq : X → ℝ}
    {u : ℝ × X → E} (hu : scalarTailDecay H freq n b ν u)
    (hH : Continuous H) (hH₀ : ∀ a, 0 < H a)
    {K : Set ℝ} (hK : IsCompact K) (hKb : K ⊆ Ioi b) :
    MemLp (fun p ↦ freq p.2 ^ n • u p) 2 ((volume.restrict K).prod ν) := by
  have hm := (hu 1 one_pos).mono_measure
    (Measure.prod_mono (Measure.restrict_mono hKb le_rfl) (le_refl ν))
  have heq (p : ℝ × X) :
      H p.1 • ((H p.1 ^ (-(1 : ℝ)) * freq p.2 ^ n) • u p) = freq p.2 ^ n • u p := by
    rw [← mul_smul, ← mul_assoc, Real.rpow_neg (hH₀ p.1).le, Real.rpow_one,
      mul_inv_cancel₀ (hH₀ p.1).ne', one_mul]
  obtain ⟨C, hC⟩ := hK.bddAbove_image hH.continuousOn
  refine hm.of_le_mul (c := C) ?_ ?_
  · exact ((hH.measurable.comp measurable_fst).aestronglyMeasurable.smul
      hm.aestronglyMeasurable).congr (Eventually.of_forall heq)
  · have hfst : QuasiMeasurePreserving Prod.fst ((volume.restrict K).prod ν)
        (volume.restrict K) := Measure.quasiMeasurePreserving_fst
    filter_upwards [hfst.ae (ae_restrict_mem hK.measurableSet)] with p hp
    rw [← heq p, norm_smul, Real.norm_of_nonneg (hH₀ p.1).le]
    exact mul_le_mul_of_nonneg_right (hC ⟨p.1, hp, rfl⟩) (norm_nonneg _)

/-- A fixed cutoff of an all-order decaying backward field has every spatial Sobolev order
in joint L² over each compact time set, at the positive source schedule scale. -/
theorem memLp_fixed_cutoff_restrict_compact {h δ : ℝ} (hh : 0 < h)
    {K : Set ℝ} (hK : IsCompact K) (hKb : K ⊆ Ioi b)
    {c : Space → ℂ} {u : ℝ × Space → ℂ} (hu : Measurable u) (hc : Measurable c)
    (hmoment : ∀ n : ℕ, Integrable (fun η ↦ japaneseBracket η ^ n * ‖c η‖))
    (hz : ∀ n : ℕ, scalarTailDecay (sourceScheduleScale h δ) japaneseBracket n b volume u)
    (n : ℕ) :
    MemLp (fun p ↦ japaneseBracket p.2 ^ n •
      complexConvolution c (fun ξ ↦ u (p.1, ξ)) p.2) 2 ((volume.restrict K).prod volume) := by
  have hH : Continuous (sourceScheduleScale h δ) :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hH₀ (a : ℝ) : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
  exact ((hz n).fixed_cutoff_convolution hH.measurable hH₀ hu hc (hmoment n)).memLp_restrict_compact hH hH₀ hK hKb

/-- A smooth compactly supported spatial cutoff of an all-order decaying backward
field has every spatial Sobolev order in L² on compact time sets. -/
theorem memLp_smooth_cutoff_restrict_compact {h δ : ℝ} (hh : 0 < h)
    {K : Set ℝ} (hK : IsCompact K) (hKb : K ⊆ Ioi b)
    {χ : Space → ℂ} {u : ℝ × Space → ℂ} (hu : Measurable u)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hz : ∀ n : ℕ, scalarTailDecay (sourceScheduleScale h δ) japaneseBracket n b volume u)
    (n : ℕ) :
    MemLp (fun p ↦ japaneseBracket p.2 ^ n •
      complexConvolution (𝓕 χ) (fun ξ ↦ u (p.1, ξ)) p.2)
      2 ((volume.restrict K).prod volume) := by
  have hχFourier : Continuous (𝓕 χ) := (𝓕 (hχc.toSchwartzMap hχ)).continuous
  exact memLp_fixed_cutoff_restrict_compact hh hK hKb hu hχFourier.measurable
    (integrable_bracket_pow_norm_fourier_of_hasCompactSupport hχ hχc) hz n

section TimeDerivative

local notation "SpatialL2" => Lp ℂ 2 (volume : Measure Space)

/-- A fixed essentially bounded spatial cutoff acting on physical spatial L². -/
noncomputable def terminalCutoffMul {χ : Space → ℂ}
    (hχ : MemLp χ ∞ (volume : Measure Space)) : SpatialL2 →L[ℝ] SpatialL2 :=
  (((ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2) (hχ.toLp χ)).restrictScalars ℝ

/-- The physical cutoff operator is multiplication by the cutoff almost everywhere. -/
theorem ae_terminalCutoffMul {χ : Space → ℂ}
    (hχ : MemLp χ ∞ (volume : Measure Space)) (f : SpatialL2) :
    (terminalCutoffMul hχ f : Space → ℂ) =ᵐ[volume] fun x ↦ χ x * f x := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) (hχ.toLp χ) f,
    hχ.coeFn_toLp] with x hx hχx
  exact hx.trans (congrArg (fun y : ℂ ↦ y * f x) hχx)

/-- On integrable Fourier profiles the physical multiplication operator agrees
with the L² inverse Fourier transform of the cutoff convolution. -/
theorem terminalCutoffMul_fourierInv {χ c u : Space → ℂ}
    (hχ : MemLp χ ∞ (volume : Measure Space)) (hc : Integrable c)
    (hcχ : 𝓕⁻ c = χ) (hu : Integrable u) (hu₂ : MemLp u 2 volume)
    (hv₂ : MemLp (complexConvolution c u) 2 volume) :
    terminalCutoffMul hχ (𝓕⁻ hu₂.toLp) = 𝓕⁻ hv₂.toLp := by
  apply Lp.ext
  filter_upwards [ae_terminalCutoffMul hχ (𝓕⁻ hu₂.toLp),
    fourierInv_toLp_ae_eq hu hu₂,
    fourierInv_toLp_ae_eq (integrable_complexConvolution hc hu) hv₂] with x hmul hin hout
  rw [hmul, hin, hout, fourierInv_complexConvolution hc hu, hcχ]

/-- At order at least two, the cutoff convolution is the Fourier representative
of the physical cutoff on almost every time slice. This applies to the field
and separately to a representative of its weak time derivative. -/
theorem ae_fourier_terminalCutoffMul {χ c : Space → ℂ} {u : ℝ × Space → ℂ}
    {z : ℝ → SpatialL2} (hχ : MemLp χ ∞ (volume : Measure Space))
    (hc : Integrable c) (hcmeas : Measurable c) (hcχ : 𝓕⁻ c = χ)
    (hH₀ : ∀ a, 0 < H a) (hn : 2 ≤ n)
    (hu : scalarTailDecay H japaneseBracket n b volume u)
    (hrep : ∀ᵐ a ∂τ b, (𝓕 (z a) : SpatialL2) =ᵐ[volume] fun ξ ↦ u (a, ξ)) :
    ∀ᵐ a ∂τ b, (𝓕 (terminalCutoffMul hχ (z a)) : SpatialL2) =ᵐ[volume]
      complexConvolution c (fun ξ ↦ u (a, ξ)) := by
  filter_upwards [hrep, hu.ae_continuous_fourierInv hH₀ hn,
    hu.ae_integrable_fourier_slice hH₀ hn one_pos] with a ha h₂ h₁
  obtain ⟨ha₂, _⟩ := h₂
  have hm : Integrable (fun η ↦ japaneseBracket η ^ (0 : ℕ) * ‖c η‖) := by
    simpa only [pow_zero, one_mul] using hc.norm
  have ha₂' : MemLp (fun ξ ↦ japaneseBracket ξ ^ (0 : ℕ) • u (a, ξ)) 2 volume := by
    simpa only [pow_zero, one_smul] using ha₂
  have hv₂ : MemLp (complexConvolution c (fun ξ ↦ u (a, ξ))) 2 volume := by
    simpa only [pow_zero, one_smul] using (cutoff_convolution_slice hcmeas hm ha₂').1
  have hz : (𝓕 (z a) : SpatialL2) = ha₂.toLp _ := Lp.ext (ha.trans ha₂.coeFn_toLp.symm)
  have hza : z a = 𝓕⁻ ha₂.toLp := by
    rw [← hz, fourierInv_fourier_eq]
  rw [hza, terminalCutoffMul_fourierInv hχ hc hcχ h₁.1 ha₂ hv₂, fourier_fourierInv_eq]
  exact hv₂.coeFn_toLp

/-- For a smooth compactly supported cutoff, the kernel in the physical
multiplication identity is its spatial Fourier transform. -/
theorem ae_fourier_terminalCutoffMul_of_hasCompactSupport
    {χ : Space → ℂ} {u : ℝ × Space → ℂ} {z : ℝ → SpatialL2}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hH₀ : ∀ a, 0 < H a) (hn : 2 ≤ n)
    (hu : scalarTailDecay H japaneseBracket n b volume u)
    (hrep : ∀ᵐ a ∂τ b, (𝓕 (z a) : SpatialL2) =ᵐ[volume] fun ξ ↦ u (a, ξ)) :
    ∀ᵐ a ∂τ b,
      (𝓕 (terminalCutoffMul ((hχc.toSchwartzMap hχ).memLp_top volume) (z a)) :
        SpatialL2) =ᵐ[volume] complexConvolution (𝓕 χ) (fun ξ ↦ u (a, ξ)) := by
  let C := hχc.toSchwartzMap hχ
  have hc : Integrable (𝓕 χ) := (𝓕 C : SchwartzMap Space ℂ).integrable
  have hχInv : 𝓕⁻ (𝓕 χ) = χ := hχ.continuous.fourierInv_fourier_eq C.integrable hc
  exact ae_fourier_terminalCutoffMul (C.memLp_top volume) hc
    (𝓕 C : SchwartzMap Space ℂ).continuous.measurable hχInv hH₀ hn hu hrep

private theorem integrable_cutoff_test {f : ℝ → SpatialL2} {φ : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioi b)) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioi b) :
    Integrable (fun a ↦ φ a • f a) := by
  have hi := (hf.integrableOn_compact_subset hφs hφc).continuousOn_smul hφ.continuousOn hφc
  exact hi.integrable_of_forall_notMem_eq_zero fun a ha ↦
    by rw [image_eq_zero_of_notMem_tsupport ha, zero_smul]

/-- A time-independent spatial cutoff commutes with the Bochner weak time derivative.
The derivative of χz is χv whenever v is the weak time derivative of z. -/
theorem weak_time_deriv_terminalCutoffMul {χ : Space → ℂ}
    (hχ : MemLp χ ∞ (volume : Measure Space)) {z v : ℝ → SpatialL2}
    (hz : LocallyIntegrableOn z (Ioi b)) (hv : LocallyIntegrableOn v (Ioi b))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi b →
      (∫ a, deriv φ a • z a) = -(∫ a, φ a • v a)) :
    LocallyIntegrableOn (fun a ↦ terminalCutoffMul hχ (z a)) (Ioi b) ∧
    LocallyIntegrableOn (fun a ↦ terminalCutoffMul hχ (v a)) (Ioi b) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi b →
      (∫ a, deriv φ a • terminalCutoffMul hχ (z a)) =
        -(∫ a, φ a • terminalCutoffMul hχ (v a)) := by
  let M := terminalCutoffMul hχ
  refine ⟨M.locallyIntegrableOn_comp hz, M.locallyIntegrableOn_comp hv, ?_⟩
  intro φ hφ hφc hφs
  have hi := integrable_cutoff_test hz (contDiff_infty_iff_deriv.mp hφ).2.continuous
    hφc.deriv (tsupport_deriv_subset.trans hφs)
  have hj := integrable_cutoff_test hv hφ.continuous hφc hφs
  change (∫ a, deriv φ a • M (z a)) = -(∫ a, φ a • M (v a))
  simp_rw [← M.map_smul]
  rw [M.integral_comp_comm hi, M.integral_comp_comm hj, hweak φ hφ hφc hφs, M.map_neg]

end TimeDerivative

end NLW
