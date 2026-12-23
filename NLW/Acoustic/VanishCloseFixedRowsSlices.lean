module

public import NLW.Acoustic.VanishCloseFixedRowsUniform
public import NLW.Acoustic.VanishCloseRowsEvolution
public import NLW.Scalar.AdjointLowRealization

import all NLW.Acoustic.VanishClosePositiveBasic
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointLowPair
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointPair
import NLW.Scalar.FourierField
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The positive field and its rate on a time slice

Lemma 8.8. On the Fourier side of a time slice the drift and the divergence operator are Weyl
operators, whose amplitudes are the Fourier coefficients of the coefficients. The positive field
`(Op(λ_b) w, Π₁ D w)` and its rate are therefore the ones of `exists_fixedRows_pairing`.

* `fixedRowsSliceDrift`, `fixedRowsSlicePotential`: the amplitudes.
* `scalarSpatialFourier_rowsDrift`, `scalarSpatialFourier_divergence`: the two operators.
* `rowsFirstRate_eq_fixedRows`, `rowsSecondRate_eq_fixedRows`: the rate.
* `fixedRowsSliceDrift_bounds`: the drift is a skew symbol of order one.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- The amplitude of the skew part of the transport on a time slice. -/
@[expose] def fixedRowsSliceDrift (D : Fin 3 → CT → ℝ) (t : ℝ) (z ξ : Space) : ℂ :=
  ∑ i, scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (t, z) * adjointSpatialDerivativeSymbol i ξ

/-- The Fourier coefficients of the metric perturbation on a time slice. -/
@[expose] def fixedRowsSlicePotential (g : Fin 3 → Fin 3 → CT → ℝ) (t : ℝ) (i j : Fin 3) (z : Space) :
    ℂ :=
  scalarSpatialFourier (fun x ↦ ((g i j x - if i = j then 1 else 0 : ℝ) : ℂ)) (t, z)

section Product

/-- The inversion formula for a real coefficient with compact time slices. -/
private theorem fixedRows_synthesis {b : CT → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : ∀ a, HasCompactSupport (b ∘ scalarSliceMap a)) (a : ℝ) :
    Integrable (fun z ↦ scalarSpatialFourier (fun x ↦ (b x : ℂ)) (a, z)) ∧
      ∀ y, (b (scalarSliceMap a y) : ℂ) =
        ∫ z, phase z y * scalarSpatialFourier (fun x ↦ (b x : ℂ)) (a, z) := by
  have hcf : HasCompactSupport ((Complex.ofRealCLM ∘ b) ∘ scalarSliceMap a) := by
    apply HasCompactSupport.of_support_subset_isCompact (hbc a)
    intro y hy
    apply subset_tsupport
    intro hz
    exact hy (Complex.ofReal_eq_zero.mpr hz)
  let f : 𝓢(Space, ℂ) :=
    hcf.toSchwartzMap ((Complex.ofRealCLM.contDiff.comp hb).comp (slice_smooth a))
  have hF : (fun z ↦ scalarSpatialFourier (fun x ↦ (b x : ℂ)) (a, z)) = 𝓕 (f : Space → ℂ) := rfl
  refine ⟨?_, fun y ↦ ?_⟩
  · rw [hF, ← SchwartzMap.fourier_coe]
    exact (𝓕 f).integrable
  · have h : 𝓕⁻ (𝓕 (f : Space → ℂ)) y = f y := by
      rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
        FourierTransform.fourierInv_fourier_eq]
    rw [show (b (scalarSliceMap a y) : ℂ) = f y from rfl, ← h, Real.fourierInv_eq']
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [smul_eq_mul, phase, real_inner_comm]
    rfl

/-- The Fourier transform of a product on a time slice. -/
theorem scalarSpatialFourier_mul_eq_weyl {b : CT → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : ∀ a, HasCompactSupport (b ∘ scalarSliceMap a)) {u : CT → ℂ} (hu : Continuous u)
    (hc : HasCompactSupport u) (t : ℝ) (x : Space) :
    scalarSpatialFourier (b • u) (t, x) =
      weylFourierOp volume (fun z _ ↦ scalarSpatialFourier (fun x ↦ (b x : ℂ)) (t, z))
        (fun x ↦ scalarSpatialFourier u (t, x)) x := by
  obtain ⟨hi, hs⟩ := fixedRows_synthesis hb hbc t
  have hf : Integrable (u ∘ scalarSliceMap t) :=
    (hu.comp (slice_smooth t).continuous).integrable_of_hasCompactSupport
      (isCompactSupport_scalarSlice hc t)
  have h := fourier_mul_phase_integral hi hf x
  refine Eq.trans (congrArg (fun f : Space → ℂ ↦ 𝓕 f x) (funext fun y ↦ ?_)) h
  rw [← hs]
  exact Complex.real_smul

/-- The Fourier transform of a derivative on a time slice. -/
theorem scalarSpatialFourier_deriv {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (i : Fin 3) (t : ℝ) (x : Space) :
    scalarSpatialFourier (fun y ↦ fderiv ℝ u y (scalarSpatialDirection i)) (t, x) =
      adjointSpatialDerivativeSymbol i x * scalarSpatialFourier u (t, x) := by
  let f : 𝓢(Space, ℂ) := (isCompactSupport_scalarSlice hc t).toSchwartzMap (hu.comp (slice_smooth t))
  have h := fourier_derivative f i x
  refine Eq.trans (congrArg (fun f : Space → ℂ ↦ 𝓕 f x) (funext fun y ↦ ?_)) h
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact (slice_direction (hu.differentiable (by simp)) t y i).symm

private theorem scalarSpatialFourier_finsetSum {ι : Type*} (s : Finset ι) {f : ι → CT → ℂ}
    (hf : ∀ i, Continuous (f i)) (hc : ∀ i, HasCompactSupport (f i)) (z : ST) :
    scalarSpatialFourier (∑ i ∈ s, f i) z = ∑ i ∈ s, scalarSpatialFourier (f i) z := by
  simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, Finset.sum_apply,
    Finset.smul_sum]
  exact integral_finsetSum _ fun i _ ↦ integrable_spatial_fourier_kernel (hf i) (hc i) z

private theorem scalarSpatialFourier_neg' (f : CT → ℂ) (z : ST) :
    scalarSpatialFourier (-f) z = -scalarSpatialFourier f z := by
  simp only [scalarSpatialFourier, Real.fourier_eq', Function.comp_apply, Pi.neg_apply, smul_neg,
    integral_neg]

end Product

section Operators

variable {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {v : CT → ℂ}

/-- (B.20): the skew part of the transport on a time slice. -/
theorem scalarSpatialFourier_rowsDrift (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (t : ℝ) (x : Space) :
    scalarSpatialFourier (rowsDrift D v) (t, x) = weylFourierOp volume (fixedRowsSliceDrift D t)
      (fun x ↦ scalarSpatialFourier v (t, x)) x := by
  have hs (i : Fin 3) (a : ℝ) := fixedRows_synthesis (hD i) (hDc i) a
  have h := congrFun (fourier_scalarTransport_of_synthesis (σ := volume)
    (k := fun i a z ↦ scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (a, z)) hD (fun i a ↦ (hs i a).1)
    (fun i a ↦ (hs i a).2) hv hc) (t, x)
  have ht : ContDiff ℝ ∞ (scalarTimeDeriv v) := (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hr := isTest_rowsDrift hD hv hc
  have h₂ := congrFun (spatial_fourier_add ht.continuous (hc.fderiv_apply ℝ (1, 0)) hr.1.continuous
    hr.2) (t, x)
  rw [← scalarTransport_eq_rowsDrift, h] at h₂
  exact (add_left_cancel h₂).symm

/-- (B.20): the divergence operator on a time slice. -/
theorem scalarSpatialFourier_divergence (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hgc : ∀ i j a, HasCompactSupport ((fun x ↦ g i j x - if i = j then 1 else 0) ∘ scalarSliceMap a))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (t : ℝ) (x : Space) :
    scalarSpatialFourier (scalarDivergenceOperator g v) (t, x) =
      ∑ i, ((2 * Real.pi * x i : ℝ) : ℂ) * fixedRowsFlux (fixedRowsSlicePotential g t)
        (fun x ↦ scalarSpatialFourier v (t, x)) i x := by
  let d (j : Fin 3) : CT → ℂ := fun y ↦ fderiv ℝ v y (scalarSpatialDirection j)
  have hd (j : Fin 3) : ContDiff ℝ ∞ (d j) := (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hdc (j : Fin 3) : HasCompactSupport (d j) := hc.fderiv_apply ℝ _
  let k (i j : Fin 3) : CT → ℝ := fun x ↦ g i j x - if i = j then 1 else 0
  have hk (i j : Fin 3) : ContDiff ℝ ∞ (k i j) := (hg i j).sub contDiff_const
  let F (i : Fin 3) : CT → ℂ := ∑ j, g i j • d j
  have hF (i : Fin 3) : ContDiff ℝ ∞ (F i) := by
    simp only [F, Fin.sum_univ_three]
    exact (((hg i 0).smul (hd 0)).add ((hg i 1).smul (hd 1))).add ((hg i 2).smul (hd 2))
  have hFc (i : Fin 3) : HasCompactSupport (F i) := by
    simp only [F, Fin.sum_univ_three]
    exact ((hdc 0).smul_left.add (hdc 1).smul_left).add (hdc 2).smul_left
  have hFe (i : Fin 3) : F i = d i + ∑ j, k i j • d j := by
    funext y
    simp only [F, k, Pi.add_apply, Finset.sum_apply, Pi.smul_apply', sub_smul, Finset.sum_sub_distrib,
      ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    abel
  have hgrad (j : Fin 3) (y : Space) : scalarSpatialFourier (d j) (t, y) =
      Complex.I * fixedRowsGrad (fun x ↦ scalarSpatialFourier v (t, x)) j y := by
    rw [scalarSpatialFourier_deriv hv hc, adjointSpatialDerivativeSymbol, fixedRowsGrad]
    push_cast
    ring
  have hFf (i : Fin 3) : scalarSpatialFourier (F i) (t, x) = Complex.I *
      fixedRowsFlux (fixedRowsSlicePotential g t) (fun x ↦ scalarSpatialFourier v (t, x)) i x := by
    have hs : ContDiff ℝ ∞ (∑ j, k i j • d j) := by
      simp only [Fin.sum_univ_three]
      exact (((hk i 0).smul (hd 0)).add ((hk i 1).smul (hd 1))).add ((hk i 2).smul (hd 2))
    have hsc : HasCompactSupport (∑ j, k i j • d j) := by
      simp only [Fin.sum_univ_three]
      exact ((hdc 0).smul_left.add (hdc 1).smul_left).add (hdc 2).smul_left
    rw [hFe, congrFun (spatial_fourier_add (hd i).continuous (hdc i) hs.continuous hsc) (t, x),
      Pi.add_apply, scalarSpatialFourier_finsetSum _ (fun j ↦ ((hk i j).smul (hd j)).continuous)
      (fun j ↦ (hdc j).smul_left), hgrad, fixedRowsFlux, mul_add, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [scalarSpatialFourier_mul_eq_weyl (hk i j) (hgc i j) (hd j).continuous (hdc j)]
    simp only [hgrad]
    rw [weylFourierOp, weylFourierOp, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ mul_left_comm _ _ _)
  have he : scalarDivergenceOperator g v =
      -∑ i, fun y ↦ fderiv ℝ (F i) y (scalarSpatialDirection i) := rfl
  rw [he, scalarSpatialFourier_neg', scalarSpatialFourier_finsetSum _
    (fun i ↦ (((hF i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous)
    (fun i ↦ (hFc i).fderiv_apply ℝ _), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarSpatialFourier_deriv (hF i) (hFc i), hFf, adjointSpatialDerivativeSymbol]
  push_cast
  linear_combination (-(2 * (Real.pi : ℂ) * (x i : ℂ) * fixedRowsFlux (fixedRowsSlicePotential g t)
    (fun x ↦ scalarSpatialFourier v (t, x)) i x)) * Complex.I_mul_I

/-- Lemma 8.8: the positive field on a time slice. -/
theorem rowsField_eq_fixedRows (η δ h : ℝ) (D : Fin 3 → CT → ℝ) (v : CT → ℂ) (t : ℝ) (x : Space) :
    rowsBracketField v (t, x) = fixedRowsField (carrierScale h δ t) η
        (fun x ↦ scalarSpatialFourier v (t, x))
        (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) 0 x ∧
      vanishClosePositiveTransport η (carrierScale h δ) D v (t, x) =
        fixedRowsField (carrierScale h δ t) η (fun x ↦ scalarSpatialFourier v (t, x))
          (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) 1 x :=
  ⟨Complex.real_smul, Complex.real_smul⟩

/-- Lemma 8.8: the first component of the rate on a time slice. -/
theorem rowsFirstRate_eq_fixedRows (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (η δ h V₀ : ℝ) (p : Fin 3 → Fin 3 → Space → ℂ) (t : ℝ) (x : Space) :
    rowsFirstRate δ h v (t, x) = fixedRowsRate (carrierScale h δ t) η V₀ (fixedRowsSliceDrift D t) p
      (fun x ↦ scalarSpatialFourier v (t, x))
      (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) 0 x := by
  have ht : ContDiff ℝ ∞ (scalarTimeDeriv v) := (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hr := isTest_rowsDrift hD hv hc
  have h := congrFun (spatial_fourier_add ht.continuous (hc.fderiv_apply ℝ (1, 0)) hr.1.continuous
    hr.2) (t, x)
  rw [← scalarTransport_eq_rowsDrift, Pi.add_apply, scalarSpatialFourier_rowsDrift hD hDc hv hc] at h
  rw [rowsFirstRate, fixedRowsRate, ite_eq_left rfl, h, add_sub_cancel_right]
  exact Complex.real_smul

/-- Lemma 8.8: the second component of the rate on a time slice. -/
theorem rowsSecondRate_eq_fixedRows (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hgc : ∀ i j a, HasCompactSupport ((fun x ↦ g i j x - if i = j then 1 else 0) ∘ scalarSliceMap a))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (η δ h : ℝ) (V₀ : ℝ → ℝ) (t : ℝ) (x : Space) :
    rowsSecondRate η δ h D g V₀ v (t, x) =
      fixedRowsRate (carrierScale h δ t) η (V₀ t) (fixedRowsSliceDrift D t)
        (fixedRowsSlicePotential g t) (fun x ↦ scalarSpatialFourier v (t, x))
        (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) 1 x := by
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have h₁ : IsTest (scalarDivergenceOperator g v) := isTest_divergence hg ⟨hv, hc⟩
  have h₂ : IsTest (rowsDrift D (scalarTransport D v)) := isTest_rowsDrift hD hT.1 hT.2
  have h : scalarSpatialFourier (rowsPrincipal D g v) (t, x) =
      -scalarSpatialFourier (scalarDivergenceOperator g v) (t, x) -
        scalarSpatialFourier (rowsDrift D (scalarTransport D v)) (t, x) := by
    rw [rowsPrincipal, sub_eq_add_neg, congrFun (spatial_fourier_add h₁.neg.1.continuous h₁.neg.2
      h₂.neg.1.continuous h₂.neg.2) (t, x), Pi.add_apply, scalarSpatialFourier_neg',
      scalarSpatialFourier_neg', ← sub_eq_add_neg]
  rw [scalarSpatialFourier_divergence hg hgc hv hc,
    scalarSpatialFourier_rowsDrift hD hDc hT.1 hT.2] at h
  rw [rowsSecondRate, fixedRowsRate, ite_eq_right one_ne_zero, h]
  exact congrArg₂ (· - ·) Complex.real_smul Complex.real_smul

end Operators

section Bounds

/-- The slice drift is a skew symbol of order one, with a constant given by the bound `C` of the
Fourier coefficients of the drift. -/
theorem fixedRowsSliceDrift_bounds {C : ℝ} (hC : 0 ≤ C) {D : Fin 3 → CT → ℝ} {t : ℝ}
    (h : ∀ i, FixedRowsAmp C fun z _ ↦ scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (t, z)) :
    FixedRowsDrift (3 * (C * (2 * Real.pi))) (fixedRowsSliceDrift D t) ∧
      ∀ z ξ, conj (fixedRowsSliceDrift D t (-z) ξ) = -fixedRowsSliceDrift D t z ξ := by
  have hπ := Real.two_pi_pos.le
  have hs (i : Fin 3) (ξ : Space) : ‖adjointSpatialDerivativeSymbol i ξ‖ ≤ 2 * Real.pi * ‖ξ‖ := by
    rw [adjointSpatialDerivativeSymbol, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le ξ i) hπ
  have hs' (i : Fin 3) (ξ ζ : Space) : adjointSpatialDerivativeSymbol i ξ -
      adjointSpatialDerivativeSymbol i ζ = adjointSpatialDerivativeSymbol i (ξ - ζ) := by
    simp only [adjointSpatialDerivativeSymbol, PiLp.sub_apply, Complex.ofReal_sub]
    ring
  have hb (z ξ : Space) : ‖fixedRowsSliceDrift D t z ξ‖ ≤
      3 * (C * (2 * Real.pi)) * ‖ξ‖ * (J z ^ (8 : ℕ))⁻¹ := by
    have hw := fixedRows_inv_nonneg z 8
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (b := ∑ _i : Fin 3, C * (J z ^ (8 : ℕ))⁻¹ * (2 * Real.pi * ‖ξ‖)) ?_)
    · rw [norm_mul]
      exact mul_le_mul ((h i).norm_le z ξ) (hs i ξ) (norm_nonneg _) (mul_nonneg hC hw)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
  refine ⟨⟨?_, fun z ξ ↦ (hb z ξ).trans ?_, fun z ξ ζ ↦ ?_⟩, fun z ξ ↦ ?_⟩
  · have hm (i : Fin 3) : Measurable fun w : Space × Space ↦
        scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (t, w.1) * adjointSpatialDerivativeSymbol i w.2 := by
      have hc : Continuous (adjointSpatialDerivativeSymbol i) := by
        unfold adjointSpatialDerivativeSymbol
        fun_prop
      exact (h i).measurable.mul (hc.measurable.comp measurable_snd)
    exact Finset.measurable_fun_sum Finset.univ fun i _ ↦ hm i
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ)
      (by positivity)) (fixedRows_inv_nonneg z 8)
  · have e : fixedRowsSliceDrift D t z ξ - fixedRowsSliceDrift D t z ζ =
        fixedRowsSliceDrift D t z (ξ - ζ) := by
      simp only [fixedRowsSliceDrift, ← Finset.sum_sub_distrib, ← mul_sub, hs']
    rw [e]
    exact hb z (ξ - ζ)
  · simp only [fixedRowsSliceDrift, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h₁ : conj (scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (t, -z)) =
        scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (t, z) := by
      simp only [scalarSpatialFourier, Real.fourier_eq', ← integral_conj]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [Function.comp_apply, smul_eq_mul]
      rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_ofReal,
        Complex.conj_I, inner_neg_right, mul_neg, mul_neg, Complex.ofReal_neg, neg_mul, neg_neg]
    have h₂ : conj (adjointSpatialDerivativeSymbol i ξ) = -adjointSpatialDerivativeSymbol i ξ := by
      simp only [adjointSpatialDerivativeSymbol, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofNat]
      ring
    rw [map_mul, h₁, h₂, mul_neg]

end Bounds

end NLW
