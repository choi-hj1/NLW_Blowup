module

public import NLW.Acoustic.VanishCloseLowActualZero
public import NLW.Scalar.HighSeparatedPhysicalTransport

import all NLW.Acoustic.VanishCloseLowActualSystem
import NLW.Acoustic.VanishCloseLowActualPairing
import NLW.Scalar.HighCrossSchwartzKernels
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The adjoints of the low operators

Lemma 8.11, with the Weyl calculus of Appendix B.4. The Weyl quantization of the conjugate symbol is
the adjoint in `L²` of space and time, and the midpoint pairing of an amplitude of order zero is the
inner product with its operator.

* `vanishCloseLowActualInner`: the inner product of two fields.
* `norm_vanishCloseLowActualInner_le`: the inner product in weighted norms.
* `integral_midpoint_eq_vanishCloseLowActualInner`: the midpoint pairing.
* `VanishCloseLowActualSymbol.inner_op`: the adjoint.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Op" => vanishCloseLowActualSymbolOp
local notation "Le" => VanishCloseLowActualLe

/-- The inner product of two fields in space and time, linear in the first one. -/
@[expose] def vanishCloseLowActualInner (u v : FT → ℂ) : ℂ := ∫ x, u x * conj (v x) ∂MFT

variable {u u' v v' : FT → ℂ} {r a b C : ℝ}

private theorem weight_mul (r : ℝ) (u v : FT → ℂ) (x : FT) :
    u x * conj (v x) = spatialFourierWeight r u x * conj (spatialFourierWeight (-r) v x) := by
  have hJ := japaneseBracket_pos x.2
  have h : (((J x.2 ^ r : ℝ) : ℂ)) * ((J x.2 ^ (-r) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hJ, add_neg_cancel, Real.rpow_zero, Complex.ofReal_one]
  simp only [spatialFourierWeight, Complex.real_smul, map_mul, Complex.conj_ofReal]
  linear_combination (-(u x * conj (v x))) * h

private theorem memLp_conj_weight (hv : Le r v b) :
    MemLp (fun x ↦ conj (spatialFourierWeight r v x)) 2 MFT := memLp_joint_conj hv.memLp

/-- The product of two fields with opposite weights is integrable. -/
theorem integrable_vanishCloseLowActualInner (hu : Le r u a) (hv : Le (-r) v b) :
    Integrable (fun x ↦ u x * conj (v x)) MFT := by
  simp only [weight_mul r u v]
  exact hu.memLp.integrable_mul (memLp_conj_weight hv)

/-- The inner product is bounded in opposite weights. -/
theorem norm_vanishCloseLowActualInner_le (hu : Le r u a) (hv : Le (-r) v b) :
    ‖vanishCloseLowActualInner u v‖ ≤ a * b := by
  have h₁ : ‖vanishCloseLowActualInner u v‖ ≤
      lpNorm (spatialFourierWeight r u) 2 MFT * lpNorm (spatialFourierWeight (-r) v) 2 MFT := by
    unfold vanishCloseLowActualInner
    simp only [weight_mul r u v]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [norm_mul, RCLike.norm_conj]
    have h₂ := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) (μ := MFT) Real.HolderConjugate.two_two
      (by simpa using hu.memLp) (by simpa using hv.memLp)
    have he {f : FT → ℂ} (hf : MemLp f 2 MFT) :
        (∫ x, ‖f x‖ ^ (2 : ℝ) ∂MFT) ^ (1 / 2 : ℝ) = lpNorm f 2 MFT := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
      norm_num
    rwa [he hu.memLp, he hv.memLp] at h₂
  exact h₁.trans (mul_le_mul hu.le hv.le lpNorm_nonneg hu.nonneg)

theorem vanishCloseLowActualInner_add_left (hu : Le r u a) (hu' : Le r u' b) (hv : Le (-r) v C) :
    vanishCloseLowActualInner (fun x ↦ u x + u' x) v =
      vanishCloseLowActualInner u v + vanishCloseLowActualInner u' v := by
  simp only [vanishCloseLowActualInner, add_mul]
  exact integral_add (integrable_vanishCloseLowActualInner hu hv)
    (integrable_vanishCloseLowActualInner hu' hv)

theorem vanishCloseLowActualInner_sub_left (hu : Le r u a) (hu' : Le r u' b) (hv : Le (-r) v C) :
    vanishCloseLowActualInner (fun x ↦ u x - u' x) v =
      vanishCloseLowActualInner u v - vanishCloseLowActualInner u' v := by
  simp only [vanishCloseLowActualInner, sub_mul]
  exact integral_sub (integrable_vanishCloseLowActualInner hu hv)
    (integrable_vanishCloseLowActualInner hu' hv)

theorem conj_vanishCloseLowActualInner (u v : FT → ℂ) :
    conj (vanishCloseLowActualInner u v) = vanishCloseLowActualInner v u := by
  unfold vanishCloseLowActualInner
  rw [← integral_conj]
  exact integral_congr_ae (.of_forall fun x ↦ by simp only [map_mul, Complex.conj_conj, mul_comm])

theorem vanishCloseLowActualInner_add_right (hu : Le r u a) (hv : Le (-r) v b) (hv' : Le (-r) v' C) :
    vanishCloseLowActualInner u (fun x ↦ v x + v' x) =
      vanishCloseLowActualInner u v + vanishCloseLowActualInner u v' := by
  simp only [vanishCloseLowActualInner, map_add, mul_add]
  exact integral_add (integrable_vanishCloseLowActualInner hu hv)
    (integrable_vanishCloseLowActualInner hu hv')

theorem vanishCloseLowActualInner_sub_right (hu : Le r u a) (hv : Le (-r) v b) (hv' : Le (-r) v' C) :
    vanishCloseLowActualInner u (fun x ↦ v x - v' x) =
      vanishCloseLowActualInner u v - vanishCloseLowActualInner u v' := by
  simp only [vanishCloseLowActualInner, map_sub, mul_sub]
  exact integral_sub (integrable_vanishCloseLowActualInner hu hv)
    (integrable_vanishCloseLowActualInner hu hv')

section Kernel

variable {q : Sym}

private theorem unweighted (h : Le 0 v b) : MemLp v 2 MFT := by
  have hv : spatialFourierWeight 0 v = v := by
    funext x
    simp only [spatialFourierWeight, Real.rpow_zero, one_smul]
  exact hv ▸ h.memLp

/-- The midpoint kernel of an amplitude of order zero is integrable. -/
theorem integrable_vanishCloseLowActual_kernel (hq : VanishCloseLowActualFamily q 0 C)
    (hu : Le 0 u a) (hv : Le 0 v b) :
    Integrable (highPhysicalMidpointKernel id q u v) (Measure.prod ν₀ MFT) := by
  have := isFiniteMeasure_highSignedShiftMeasure
  refine integrable_high_separated_shift_kernel (A := fun _ ↦ C) measurable_id hq.measurable
    (integrable_const _) (fun t z x ↦ ?_) hu.measurable hv.measurable (unweighted hu) (unweighted hv)
  simpa only [Real.rpow_zero, mul_one] using hq.norm_le t z x

/-- The midpoint pairing is the inner product with the operator. -/
theorem integral_midpoint_eq_vanishCloseLowActualInner (hq : VanishCloseLowActualFamily q 0 C)
    (hu : Le 0 u a) (hv : Le 0 v b) :
    ∫ x, highPhysicalMidpointKernel id q u v x ∂(Measure.prod ν₀ MFT) =
      vanishCloseLowActualInner (vanishCloseLowActualOp q u) v := by
  have := isFiniteMeasure_highSignedShiftMeasure
  rw [integral_prod_symm _ (integrable_vanishCloseLowActual_kernel hq hu hv)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact integral_mul_const (conj (v x)) fun z : Space ↦
    q x.1 z (x.2 - (1 / 2 : ℝ) • z) * u (x.1, x.2 - z)

/-- The midpoint pairing of the adjoint amplitude is the conjugate with the fields exchanged. -/
private theorem integral_midpoint_adjoint (hq : VanishCloseLowActualFamily q 0 C)
    (hu : Le 0 u a) (hv : Le 0 v b) {q' : Sym}
    (hq' : ∀ t z ξ, q' t z ξ = conj (q t (-z) ξ)) :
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
      (by fun_prop)).mul (hv.measurable.comp (f := fun p : Space × FT ↦ (p.2.1, p.2.2 - id p.1))
        (by fun_prop))).mul (Complex.continuous_conj.measurable.comp
          (hu.measurable.comp measurable_snd))
  have hc := integral_map (μ := Measure.prod ν₀ MFT) he.measurable.aemeasurable
    (f := highPhysicalMidpointKernel id q' v u) hk.aestronglyMeasurable
  rw [he.map_eq] at hc
  rw [hc, ← integral_conj]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  have h₁ : p.2.2 - p.1 - (1 / 2 : ℝ) • -p.1 = p.2.2 - (1 / 2 : ℝ) • p.1 := by module
  have h₂ : p.2.2 - p.1 - -p.1 = p.2.2 := by module
  simp only [highPhysicalMidpointKernel, id_eq, h₁, h₂, hq', neg_neg, map_mul, Complex.conj_conj]
  ring

end Kernel

/-- The amplitude of the conjugate symbol. -/
theorem vanishCloseLowActualAmp_conj (y₀ : Space) (s : Space → Space → ℂ) (z ξ : Space) :
    vanishCloseLowActualAmp y₀ (fun y ξ ↦ conj (s y ξ)) z ξ =
      conj (vanishCloseLowActualAmp y₀ s (-z) ξ) := by
  have hF (f : Space → ℂ) (w : Space) : 𝓕 (fun y ↦ conj (f y)) w = conj (𝓕 f (-w)) := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul, map_mul, inner_neg_right, neg_neg,
      ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  by_cases hz : z = 0
  · simp only [vanishCloseLowActualAmp, hz, neg_zero, highSignedShiftAmplitude,
      signedAtomShiftAmplitude, ite_true, Complex.real_smul, map_mul, Complex.conj_ofReal]
  · simp only [vanishCloseLowActualAmp, highSignedShiftAmplitude, signedAtomShiftAmplitude,
      neg_eq_zero, ite_eq_right hz, japaneseBracket_neg, Complex.real_smul, map_mul,
      Complex.conj_ofReal, windowSpatialFourier, smul_neg]
    refine congrArg ((↑(J z ^ (12 : ℕ)) : ℂ) * ·) ?_
    rw [← hF]
    simp only [map_sub]

namespace VanishCloseLowActualSymbol

variable {K : Set Space} {y₀ : Space} {j M : ℝ} {s : Sym}

theorem conj_symbol (h : VanishCloseLowActualSymbol K y₀ j M s) :
    VanishCloseLowActualSymbol K y₀ j M fun t y ξ ↦ conj (s t y ξ) where
  smooth t := Complex.conjCLE.contDiff.comp (h.smooth t)
  measurable := Complex.continuous_conj.measurable.comp h.measurable
  exterior t y hy := by
    funext ξ
    rw [congrFun (h.exterior t y hy) ξ]
  jets t n hn y ξ := by
    have he := Complex.conjLIE.norm_iteratedFDeriv_comp_left
      (fun x : Space × Space ↦ s t x.1 (J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) n
    exact he.trans_le (h.jets t n hn y ξ)

/-- The quantization of the conjugate symbol is the adjoint. -/
theorem inner_op (h : VanishCloseLowActualSymbol K y₀ 0 M s) (hK : IsCompact K) (hy₀ : y₀ ∉ K)
    (hu : Le 0 u a) (hv : Le 0 v b) :
    vanishCloseLowActualInner (Op y₀ s u) v =
      vanishCloseLowActualInner u (Op y₀ (fun t y ξ ↦ conj (s t y ξ)) v) := by
  obtain ⟨_, _, hD⟩ := exists_lowActual_family hK hy₀ (j := 0) h.nonneg
  have h₁ := integral_midpoint_eq_vanishCloseLowActualInner (hD _ h) hu hv
  have h₂ := integral_midpoint_eq_vanishCloseLowActualInner (hD _ h.conj_symbol) hv hu
  have h₃ := integral_midpoint_adjoint (hD _ h) hu hv
    (q' := fun t ↦ vanishCloseLowActualAmp y₀ fun y ξ ↦ conj (s t y ξ))
    fun t z ξ ↦ vanishCloseLowActualAmp_conj y₀ (s t) z ξ
  rw [h₂, h₁] at h₃
  have h₄ := congrArg conj h₃
  rw [Complex.conj_conj, conj_vanishCloseLowActualInner] at h₄
  exact h₄.symm

end VanishCloseLowActualSymbol

end NLW
