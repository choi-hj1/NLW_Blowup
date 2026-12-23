module

public import NLW.Scalar.WeightedLevelInverse
public import NLW.Scalar.TemporalPhysicalEquation

import NLW.Scalar.WeightedSourceLocal
import NLW.Scalar.BackwardWaveRange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-! # The weighted level inverse as input to the localized temporal estimate -/

public section

noncomputable section

open Filter FourierTransform MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "chart[" f "]" => jointSpatialSlice (temporalHnegTwoProfile (f))

section Weights

variable {A t K : ℕ → ℝ} {h δ Cb a : ℝ}
variable (hS : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "L" => levelDelayLog h δ
local notation "H" => sourceScheduleScale h δ
local notation "W[" s "]" => weightedLevelFrequencyWeight hS t K (100 * δ) h δ s
local notation "P" => sourceX0Profile H W[Cb⁻¹]
local notation "m" => weightedFourierSourceReciprocal L W[Cb⁻¹]

private theorem weighted_level_temporal_source_decode
    (hL : ∀ x > a, 0 < L x) {F : ST → ℂ}
    (hF : MemLp (P F) 2 (sourceTailMeasure a)) :
    (fun z ↦ m z • hF.toLp (P F) z) =ᵐ[sourceTailMeasure a] F := by
  have hpos (s : ℝ) (z : ST) := weightedLevelFrequencyWeight_pos hS t K (100 * δ) h δ s z
  have hm : ∀ᵐ z ∂sourceTailMeasure a, m z ≠ 0 := by
    filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
    rw [weightedFourierSourceReciprocal_eq_inv _ _ (hL _ hz).le]
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero
      (Real.rpow_pos_of_pos (hL _ hz) _).ne' (hpos _ _).ne')
      (inv_ne_zero (japaneseBracket_pos _).ne'))
  apply weightedFourier_decode_of_encode_ae hm
  filter_upwards [hF.coeFn_toLp, ae_time_gt_on_late_product volume volume a] with z hz ht
  change hF.toLp (P F) z = _
  rw [hz, weightedFourierSourceReciprocal_eq_inv _ _ (hL _ ht).le, inv_inv]
  rw [sourceX0Profile, ← mul_smul, sourceTimeWeight, levelDelayLog, mul_assoc]

/-- On the very same tail, the weighted inverse gives the two input profiles
of the scheduled temporal estimate with field constant one. The inverse's
source coordinate decodes to the original Fourier source almost everywhere. -/
theorem weighted_level_temporal_input
    (hL : ∀ x > a, 0 < L x)
    (G : E[a] →L[ℝ] E[a]) (hG : ‖G‖ ≤ 1) {F : ST → ℂ}
    (hF : MemLp (P F) 2 (sourceTailMeasure a)) :
    let f := hF.toLp (P F)
    let w : ST → ℂ := fun z ↦ (W[Cb] z)⁻¹ • G f z
    let W₀ := sourceTemporalWeightedProfile hS t K (100 * δ) h δ Cb 0 w
    (fun z ↦ m z • f z) =ᵐ[sourceTailMeasure a] F ∧
      MemLp W₀ 2 (sourceTailMeasure a) ∧
      lpNorm W₀ 2 (sourceTailMeasure a) ≤ 1 * sourceX0 (sourceTailMeasure a) H W[Cb⁻¹] F := by
  intro f w W₀
  have hpos (s : ℝ) (z : ST) := weightedLevelFrequencyWeight_pos hS t K (100 * δ) h δ s z
  have hdecode := weighted_level_temporal_source_decode hS hL hF
  have hcancel : W₀ = ⇑(G f) := by
    funext z
    change (W[Cb] z * (sourceTemporalMultiplier h δ z.1 (japaneseBracket z.2))⁻¹ ^ (0 : ℕ)) •
      ((W[Cb] z)⁻¹ • G f z) = G f z
    rw [pow_zero, mul_one, smul_inv_smul₀ (hpos _ _).ne']
  refine ⟨hdecode, hcancel ▸ Lp.memLp (G f), ?_⟩
  rw [hcancel, ← toReal_eLpNorm, ← Lp.norm_def, sourceX0, ← toReal_eLpNorm, ← Lp.norm_toLp _ hF]
  exact (G.le_opNorm f).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg _))

end Weights

private theorem compact_support_postcomp {f : ST → ℂ} {g : ℂ → ℝ}
    (hg : g 0 = 0) (hf : HasCompactSupport f) :
    HasCompactSupport (g ∘ f) := hf.mono fun z hz h ↦ hz (by rw [Function.comp_apply, h, hg])

private theorem support_postcomp {f : ST → ℂ} {g : ℂ → ℝ} (hg : g 0 = 0) :
    tsupport (g ∘ f) ⊆ tsupport f :=
  closure_mono fun z hz h ↦ hz (by rw [Function.comp_apply, h, hg])

private theorem wave_comp_clm {B : ST → Space} {c : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {p : ST → ℂ} (hp : ContDiff ℝ ∞ p) (Q : ℂ →L[ℝ] ℂ) :
    backwardTestWave B c d (Q ∘ p) = Q ∘ backwardTestWave B c d p := by
  have hder {u : ST → ℂ} (hu : Differentiable ℝ u) (z e : ST) :
      fderiv ℝ (Q ∘ u) z e = Q (fderiv ℝ u z e) :=
    congrArg (fun F : ST →L[ℝ] ℂ ↦ F e) (Q.hasFDerivAt.comp z (hu z).hasFDerivAt).fderiv
  have hshift {u : ST → ℂ} (hu : Differentiable ℝ u) :
      backwardShiftedTransport B c (Q ∘ u) = Q ∘ backwardShiftedTransport B c u := by
    funext z
    simp only [backwardShiftedTransport, hder hu, Function.comp_apply, map_add, map_smul]
  have hs : ContDiff ℝ ∞ (backwardShiftedTransport B c p) :=
    ((hp.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hB)).add (hc.smul hp)
  have hflux (i : Fin 3) : (fun z ↦ ∑ j : Fin 3,
      d i j z • fderiv ℝ (Q ∘ p) z (0, EuclideanSpace.single j 1)) =
      Q ∘ (fun z ↦ ∑ j : Fin 3, d i j z • fderiv ℝ p z (0, EuclideanSpace.single j 1)) := by
    funext z
    simp only [Function.comp_apply, hder (hp.differentiable (by simp)), map_sum, map_smul]
  have hfs (i : Fin 3) : ContDiff ℝ ∞ (fun z ↦ ∑ j : Fin 3,
      d i j z • fderiv ℝ p z (0, EuclideanSpace.single j 1)) :=
    ContDiff.sum fun j _ ↦ (hd i j).smul ((hp.fderiv_right (by simp)).clm_apply contDiff_const)
  funext z
  simp only [backwardTestWave, hshift (hp.differentiable (by simp)),
    hshift (hs.differentiable (by simp)), hflux, Function.comp_apply,
    hder ((hfs _).differentiable (by simp)), map_sub, map_sum]

private theorem wave_add {B : ST → Space} {c : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {p q : ST → ℂ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    backwardTestWave B c d (p + q) = backwardTestWave B c d p + backwardTestWave B c d q := by
  have hshift {u v : ST → ℂ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
      backwardShiftedTransport B c (u + v) =
        backwardShiftedTransport B c u + backwardShiftedTransport B c v := by
    funext z
    simp only [backwardShiftedTransport, fderiv_add (hu z) (hv z), Pi.add_apply, add_apply, smul_add]
    abel
  have hflux (i : Fin 3) : (fun z ↦ ∑ j : Fin 3,
      d i j z • fderiv ℝ (p + q) z (0, EuclideanSpace.single j 1)) =
      (fun z ↦ ∑ j : Fin 3, d i j z • fderiv ℝ p z (0, EuclideanSpace.single j 1)) +
      (fun z ↦ ∑ j : Fin 3, d i j z • fderiv ℝ q z (0, EuclideanSpace.single j 1)) := by
    funext z
    simp only [fderiv_add (hp.differentiable (by simp) z) (hq.differentiable (by simp) z),
      add_apply, smul_add, Pi.add_apply, Finset.sum_add_distrib]
  have hdiff (i : Fin 3) {r : ST → ℂ} (hr : ContDiff ℝ ∞ r) :
      Differentiable ℝ (fun z ↦ ∑ j : Fin 3, d i j z • fderiv ℝ r z
        (0, EuclideanSpace.single j 1)) :=
    (ContDiff.sum fun j (_ : j ∈ Finset.univ) ↦
      (hd i j).smul ((hr.fderiv_right (by simp)).clm_apply
        (contDiff_const : ContDiff ℝ ∞ (fun _ : ST ↦ ((0, EuclideanSpace.single j 1) : ST))))).differentiable
      (by simp)
  have hsd {r : ST → ℂ} (hr : ContDiff ℝ ∞ r) :
      Differentiable ℝ (backwardShiftedTransport B c r) :=
    (((hr.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hB)).add
      (hc.smul hr)).differentiable (by simp)
  funext z
  rw [Pi.add_apply, backwardTestWave, backwardTestWave, backwardTestWave,
    hshift (hp.differentiable (by simp)) (hq.differentiable (by simp)),
    hshift (hsd hp) (hsd hq)]
  simp only [Pi.add_apply, hflux, fderiv_add (hdiff _ hp z) (hdiff _ hq z), add_apply, Finset.sum_add_distrib]
  abel

local notation "waveOp[" B "," c "," d "," V "]" =>
  (fun (p : ST → ℂ) (z : ST) ↦ backwardTestWave B c d p z + V z • p z)

private theorem waveOp_comp_clm {B : ST → Space} {c : ST → ℝ} (V : ST → ℝ) {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {p : ST → ℂ} (hp : ContDiff ℝ ∞ p) (Q : ℂ →L[ℝ] ℂ) (z : ST) :
    waveOp[B,c,d,V] (Q ∘ p) z = Q (waveOp[B,c,d,V] p z) := by
  simp only [wave_comp_clm hB hc hd hp Q, Function.comp_apply, map_add, map_smul]

private theorem smooth_ofReal_test {p : ST → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (fun z ↦ ((p : ST → ℝ) z : ℂ)) := Complex.ofRealCLM.contDiff.comp hp

/-- The full real scalar adjoint on compact tests, in physical Euclidean
coordinates. Its shifted transport includes the half divergence in `c`.
The potential includes both the spatial term and the time-only term. -/
def weightedLevelWaveAdjoint (D : Set ST)
    {B : ST → Space} {c V : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) :
    weightedLevelCompactTests D →ₗ[ℝ] (ST → ℝ) where
  toFun p z := (waveOp[B,c,d,V] (fun q ↦ ((p : ST → ℝ) q : ℂ)) z).re
  map_add' p q := by
    let P : ST → ℂ := fun z ↦ ((p : ST → ℝ) z : ℂ)
    let Q : ST → ℂ := fun z ↦ ((q : ST → ℝ) z : ℂ)
    have he : (fun z ↦ (((p + q : weightedLevelCompactTests D) : ST → ℝ) z : ℂ)) = P + Q := by
      funext z
      simp only [Submodule.coe_add, Pi.add_apply, Complex.ofReal_add, P, Q]
    funext z
    change (waveOp[B,c,d,V] (fun z ↦ (((p + q : weightedLevelCompactTests D) : ST → ℝ) z : ℂ)) z).re =
      (waveOp[B,c,d,V] P z).re + (waveOp[B,c,d,V] Q z).re
    rw [he]
    simp only [wave_add hB hc hd (show ContDiff ℝ ∞ P from smooth_ofReal_test p.property.1)
      (show ContDiff ℝ ∞ Q from smooth_ofReal_test q.property.1), Pi.add_apply, smul_add, Complex.add_re]
    abel
  map_smul' r p := by
    let Q : ℂ →L[ℝ] ℂ := r • ContinuousLinearMap.id ℝ ℂ
    let P : ST → ℂ := fun z ↦ ((p : ST → ℝ) z : ℂ)
    have he : (fun z ↦ (((r • p : weightedLevelCompactTests D) : ST → ℝ) z : ℂ)) = Q ∘ P := by
      funext z
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
        Q, P, Function.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        Complex.real_smul]
    funext z
    change (waveOp[B,c,d,V] (fun z ↦ (((r • p : weightedLevelCompactTests D) : ST → ℝ) z : ℂ)) z).re =
      r * (waveOp[B,c,d,V] P z).re
    rw [he, waveOp_comp_clm V hB hc hd (show ContDiff ℝ ∞ P from smooth_ofReal_test p.property.1)]
    simp only [Q, smul_apply, ContinuousLinearMap.id_apply, Complex.smul_re, smul_eq_mul]

/-- The complexification of the actual real adjoint is the full differential
expression, pointwise on the complexified real test. -/
theorem weightedLevelWaveAdjoint_apply {D : Set ST}
    {B : ST → Space} {c V : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (p : weightedLevelCompactTests D) (z : ST) :
    (weightedLevelWaveAdjoint (V := V) D hB hc hd p z : ℂ) =
      waveOp[B,c,d,V] (fun q ↦ ((p : ST → ℝ) q : ℂ)) z := by
  unfold weightedLevelWaveAdjoint
  let P : ST → ℂ := fun q ↦ ((p : ST → ℝ) q : ℂ)
  let Q := Complex.ofRealCLM.comp Complex.reCLM
  have hQ : Q ∘ P = P := funext fun q ↦ by simp [Q, P]
  have h := waveOp_comp_clm V hB hc hd (smooth_ofReal_test p.property.1) Q z
  rw [hQ] at h
  exact h.symm

private theorem weightedLevelWaveAdjoint_test {D : Set ST}
    {B : ST → Space} {c V : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ V) (p : weightedLevelCompactTests D) :
    let q := fun z ↦ (weightedLevelWaveAdjoint (V := V) D hB hc hd p z : ℂ)
    ContDiff ℝ ∞ q ∧ HasCompactSupport q := by
  intro q
  let pC := fun z ↦ ((p : ST → ℝ) z : ℂ)
  have hs : ContDiff ℝ ∞ pC := smooth_ofReal_test p.property.1
  have hpc : HasCompactSupport pC := p.property.2.1.comp_left Complex.ofReal_zero
  have he : q = waveOp[B,c,d,V] pC := funext (weightedLevelWaveAdjoint_apply hB hc hd p)
  rw [he]
  exact ⟨(contDiff_backwardTestWave hB hc hd hs).add (hV.smul hs),
    (hasCompactSupport_backwardTestWave B c d hpc).add (hpc.smul_left (f := V))⟩

/-- The actual adjoint supplies the spatial integrability and the weighted
joint square integrability required to form the inverse test coordinate. -/
theorem weightedLevelWaveAdjoint_integrable {D : Set ST}
    {B : ST → Space} {c V : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ V) {A t K : ℕ → ℝ} {h δ γ Cb a : ℝ}
    (hS : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (p : weightedLevelCompactTests D) :
    let q := weightedLevelWaveAdjoint (V := V) D hB hc hd p
    (∀ x, Integrable (fun y : Space ↦ (q (x, y) : ℂ))) ∧
      MemLp (fun z ↦ (weightedLevelFrequencyWeight hS t K γ h δ Cb z)⁻¹ •
        weightedLevelTestFourier q z) 2 (sourceTailMeasure a) := by
  intro q
  obtain ⟨hs, hpc⟩ := weightedLevelWaveAdjoint_test hB hc hd hV p
  refine ⟨fun x ↦ (weightedPhysicalTestSlice _ hs hpc x).integrable, ?_⟩
  have hm : backwardSourceMeasure a = sourceTailMeasure a := by
    rw [backwardSourceMeasure, sourceTailMeasure, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ]
  have hf := memLp_weighted_spatial_fourier_wave hs hpc a
    (w := fun _ ↦ (1 : ℝ)) measurable_const continuousOn_const (j := 0) (by decide)
  have hq : MemLp (weightedLevelTestFourier q) 2 (sourceTailMeasure a) := by
    change MemLp (fun z : ST ↦ 𝓕 (fun y : Space ↦ (q (z.1, y) : ℂ)) z.2)
      2 (sourceTailMeasure a)
    simpa only [hm, zpow_zero, mul_one, one_smul] using hf
  apply hq.of_le ((measurable_weightedLevelFrequencyWeight ht hS K γ h δ Cb).inv.aestronglyMeasurable.smul
    hq.aestronglyMeasurable)
  filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
  have hw : 1 ≤ weightedLevelFrequencyWeight hS t K γ h δ Cb z :=
    (smoothScheduleWeight_mem_Icc (t := t) (K := K) (h := h) (s := Cb)
      (freq := japaneseBracket z.2) hS ht hγ hδ (ha.trans hz.le)).1
  change ‖(weightedLevelFrequencyWeight hS t K γ h δ Cb z)⁻¹ • weightedLevelTestFourier q z‖ ≤
    ‖weightedLevelTestFourier q z‖
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hw))]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hw)

private theorem compact_fourier_pair {a : ℝ} {u p : ST → ℂ}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hu : MemLp u 2 (sourceTailMeasure a)) (j : ℤ) (hj : j ≤ 4) :
    Integrable (fun z ↦ u z *
      conj ((japaneseBracket z.2 ^ j) • 𝓕 (fun x ↦ p (z.1, x)) z.2))
      (sourceTailMeasure a) := by
  have hm : backwardSourceMeasure a = sourceTailMeasure a := by
    rw [backwardSourceMeasure, sourceTailMeasure, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ]
  have htest := memLp_weighted_spatial_fourier_wave hp hpc a
    (w := fun _ ↦ (1 : ℝ)) measurable_const continuousOn_const (j := j) hj
  rw [hm] at htest
  have ht : MemLp (fun z : ST ↦ (japaneseBracket z.2 ^ j) •
      𝓕 (fun x ↦ p (z.1, x)) z.2) 2 (sourceTailMeasure a) := by
    simpa only [one_mul] using htest
  have hc := Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap
  have hconj : MemLp (fun z : ST ↦ conj ((japaneseBracket z.2 ^ j) •
      𝓕 (fun x ↦ p (z.1, x)) z.2)) 2 (sourceTailMeasure a) := by
    apply (Complex.conjCLE.toContinuousLinearMap.comp_memLp' ht).ae_eq
    exact ae_of_all _ fun z ↦ Complex.conjCLE_apply _
  exact hu.integrable_mul hconj

private theorem fourierInv_schwartz_conj (p q : 𝓢(Space, ℂ)) (h : ∀ x, q x = conj (p x)) :
    ∀ ξ, (𝓕⁻ q : 𝓢(Space, ℂ)) ξ = conj ((𝓕 p : 𝓢(Space, ℂ)) ξ) := by
  intro ξ
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe,
    show (q : Space → ℂ) = fun x ↦ conj (p x) from funext h,
    Real.fourierInv_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    simp only [smul_eq_mul, ← Complex.exp_conj, Complex.ofReal_neg, neg_mul,
      map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, neg_neg]

private theorem integral_level_field_test {a : ℝ} {w p : ST → ℂ}
    (hw : MemLp w 2 (sourceTailMeasure a)) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (q : ℝ → 𝓢(Space, ℂ)) (hq : ∀ t x, q t x = conj (p (t, x))) :
    let I := fun t ↦ backwardBesselReconstruct 0 (jointSpatialSlice w t) (q t)
    Integrable I ν[a] ∧ (∫ t, I t ∂ν[a]) =
      ∫ z, w z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2) ∂sourceTailMeasure a := by
  intro I
  have hi : Integrable (fun z : ST ↦ w z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2))
      (sourceTailMeasure a) := by
    simpa only [zpow_zero, one_smul] using compact_fourier_pair hp hpc hw 0 (by decide)
  have he : I =ᵐ[ν[a]] fun t ↦ ∫ ξ, w (t, ξ) * conj (𝓕 (fun x ↦ p (t, x)) ξ) := by
    filter_upwards [(memLp_jointSpatialSlice hw).2.1] with t ht
    have ht' : ⇑(jointSpatialSlice w t) =ᵐ[volume]
        fun ξ ↦ ((japaneseBracket ξ ^ (0 : ℤ) : ℝ) : ℂ) * w (t, ξ) := by
      simpa only [zpow_zero, Complex.ofReal_one, one_mul] using ht
    have hpq := (temporal_fourier_reconstruct_pair 0 ht' (𝓕⁻ (q t))).2
    rw [TemperedDistribution.fourier_apply, fourier_fourierInv_eq, Int.cast_zero] at hpq
    change backwardBesselReconstruct 0 (jointSpatialSlice w t) (q t) = _
    rw [hpq]
    apply integral_congr_ae
    exact ae_of_all _ fun ξ ↦ by
      dsimp only
      rw [fourierInv_schwartz_conj (weightedPhysicalTestSlice p hp hpc t) (q t) (hq t),
        SchwartzMap.fourier_coe, mul_comm]
      exact congrArg (fun g : Space → ℂ ↦ w (t, ξ) * conj (𝓕 g ξ))
        (funext (weightedPhysicalTestSlice_apply hp hpc t))
  exact ⟨hi.integral_prod_left.congr he.symm, (integral_congr_ae he).trans (integral_prod _ hi).symm⟩

private theorem integral_level_source_test {a : ℝ} {F p : ST → ℂ}
    (hF : MemLp (sourceHnegOneProfile F) 2 (sourceTailMeasure a))
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (q : ℝ → 𝓢(Space, ℂ)) (hq : ∀ t x, q t x = conj (p (t, x))) :
    let I := fun t ↦ physicalHnegOneSlice (jointSpatialSlice (sourceHnegOneProfile F) t) (q t)
    Integrable I ν[a] ∧ (∫ t, I t ∂ν[a]) =
      ∫ z, F z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2) ∂sourceTailMeasure a := by
  intro I
  have hi : Integrable (fun z : ST ↦ F z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2))
      (sourceTailMeasure a) := by
    apply (compact_fourier_pair hp hpc hF 1 (by decide)).congr
    exact ae_of_all _ fun z ↦ by
      simp only [sourceHnegOneProfile, zpow_one, Complex.real_smul, Complex.ofReal_inv,
        map_mul, Complex.conj_ofReal]
      rw [mul_mul_mul_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (japaneseBracket_pos _).ne'),
        one_mul]
  have he : I =ᵐ[ν[a]] fun t ↦ ∫ ξ, F (t, ξ) * conj (𝓕 (fun x ↦ p (t, x)) ξ) := by
    filter_upwards [(memLp_jointSpatialSlice hF).2.1] with t ht
    exact physicalHnegOneSlice_apply ht (weightedPhysicalTestSlice p hp hpc t) (q t) (hq t)
  exact ⟨hi.integral_prod_left.congr he.symm, (integral_congr_ae he).trans (integral_prod _ hi).symm⟩


private theorem fourier_split_test {p u v : ST → ℂ}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (he : ∀ z, p z = u z + Complex.I * v z) (z : ST) :
    𝓕 (fun x ↦ p (z.1, x)) z.2 =
      𝓕 (fun x ↦ u (z.1, x)) z.2 + Complex.I * 𝓕 (fun x ↦ v (z.1, x)) z.2 := by
  let P := weightedPhysicalTestSlice p hp hpc z.1
  let U := weightedPhysicalTestSlice u hu huc z.1
  let V := weightedPhysicalTestSlice v hv hvc z.1
  have h : P = U + Complex.I • V := SchwartzMap.ext fun x ↦ he (z.1, x)
  change (𝓕 P : 𝓢(Space, ℂ)) z.2 = (𝓕 U : 𝓢(Space, ℂ)) z.2 + Complex.I * (𝓕 V : 𝓢(Space, ℂ)) z.2
  rw [h, FourierTransform.fourier_add, FourierTransform.fourier_smul]
  rfl

private theorem integral_split_pair {a : ℝ} {w p u v : ST → ℂ}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (he : ∀ z, p z = u z + Complex.I * v z)
    (hiu : Integrable (fun z : ST ↦ w z * conj (𝓕 (fun x ↦ u (z.1, x)) z.2)) (sourceTailMeasure a))
    (hiv : Integrable (fun z : ST ↦ w z * conj (𝓕 (fun x ↦ v (z.1, x)) z.2)) (sourceTailMeasure a)) :
    (∫ z : ST, w z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2) ∂sourceTailMeasure a) =
      (∫ z : ST, w z * conj (𝓕 (fun x ↦ u (z.1, x)) z.2) ∂sourceTailMeasure a) +
        conj Complex.I * ∫ z : ST, w z * conj (𝓕 (fun x ↦ v (z.1, x)) z.2) ∂sourceTailMeasure a := by
  simp_rw [fourier_split_test hp hpc hu huc hv hvc he, map_add, map_mul, mul_add,
    ← mul_left_comm (conj Complex.I)]
  rw [integral_add hiu (hiv.const_mul _), integral_const_mul]

section Physical

variable {a : ℝ} {Ω : Set Space} {B : ST → Space} {c V : ST → ℝ}
variable {d : Fin 3 → Fin 3 → ST → ℝ}

local notation "wave" => backwardTestWave B c d
local notation "op" => (fun (p : ST → ℂ) (z : ST) ↦ wave p z + V z • p z)
local notation "testSpace" => weightedLevelCompactTests (Set.prod (Ioi a) Ω)

/-- A Hermitian solution and source turn the inverse's real compact-test
pairing into the complex Fourier pairing for the full physical adjoint,
including its real potential. -/
theorem weighted_level_complex_adjoint_pairing
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ V) (adjoint : testSpace →ₗ[ℝ] (ST → ℝ))
    (hAdj : ∀ (v : testSpace) z, (adjoint v z : ℂ) = op (fun q ↦ ((v : ST → ℝ) q : ℂ)) z)
    {w F : ST → ℂ} (hw : joint_hermitian_ae (sourceTailMeasure a) w)
    (hF : joint_hermitian_ae (sourceTailMeasure a) F)
    (hpair : ∀ v : testSpace,
      let l := fun z ↦ w z * conj (weightedLevelTestFourier (adjoint v) z)
      let r := fun z ↦ F z * conj (weightedLevelTestFourier (v : ST → ℝ) z)
      Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
      (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a)
    {p : ST → ℂ} (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioi a ×ˢ Ω) :
    (∫ z : ST, w z * conj (𝓕 (fun x ↦ op p (z.1, x)) z.2) ∂sourceTailMeasure a) =
      ∫ z : ST, F z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2) ∂sourceTailMeasure a := by
  let R (Q : ℂ →L[ℝ] ℝ) : testSpace :=
    ⟨Q ∘ p, Q.contDiff.comp hp, compact_support_postcomp (map_zero Q) hpc,
      (support_postcomp (map_zero Q)).trans hps⟩
  let q (Q : ℂ →L[ℝ] ℝ) : ST → ℂ := fun z ↦ (((R Q : testSpace) : ST → ℝ) z : ℂ)
  have qs (Q : ℂ →L[ℝ] ℝ) : ContDiff ℝ ∞ (q Q) := Complex.ofRealCLM.contDiff.comp (R Q).property.1
  have qc (Q : ℂ →L[ℝ] ℝ) : HasCompactSupport (q Q) :=
    (R Q).property.2.1.comp_left Complex.ofReal_zero
  have os {r : ST → ℂ} (hr : ContDiff ℝ ∞ r) : ContDiff ℝ ∞ (op r) :=
    (contDiff_backwardTestWave hB hc hd hr).add (hV.smul hr)
  have oc {r : ST → ℂ} (hr : HasCompactSupport r) : HasCompactSupport (op r) :=
    (hasCompactSupport_backwardTestWave B c d hr).add (hr.smul_left (f := V))
  have ho (Q : ℂ →L[ℝ] ℝ) (z : ST) : op (q Q) z = (Q (op p z) : ℂ) := by
    have he := congrFun (wave_comp_clm hB hc hd hp (Complex.ofRealCLM.comp Q)) z
    change wave (q Q) z = (Q (wave p z) : ℂ) at he
    change wave (q Q) z + V z • q Q z = _
    rw [he, map_add]
    change _ = Complex.ofRealCLM (Q (wave p z) + Q (V z • p z))
    rw [map_add, map_smul, map_smul]
    rfl
  have hs (z : ST) : p z = q Complex.reCLM z + Complex.I * q Complex.imCLM z := by
    change p z = ((p z).re : ℂ) + Complex.I * ((p z).im : ℂ)
    rw [mul_comm, Complex.re_add_im]
  have ht (z : ST) :
      op p z = op (q Complex.reCLM) z + Complex.I * op (q Complex.imCLM) z := by
    rw [ho Complex.reCLM, ho Complex.imCLM, mul_comm]
    exact (Complex.re_add_im _).symm
  have htest (Q : ℂ →L[ℝ] ℝ) :
      Integrable (fun z : ST ↦ w z * conj (𝓕 (fun x ↦ op (q Q) (z.1, x)) z.2))
        (sourceTailMeasure a) ∧
      Integrable (fun z : ST ↦ F z * conj (𝓕 (fun x ↦ q Q (z.1, x)) z.2))
        (sourceTailMeasure a) ∧
      (∫ z : ST, w z * conj (𝓕 (fun x ↦ op (q Q) (z.1, x)) z.2) ∂sourceTailMeasure a) =
        ∫ z : ST, F z * conj (𝓕 (fun x ↦ q Q (z.1, x)) z.2) ∂sourceTailMeasure a := by
    obtain ⟨hl, hr, he⟩ := hpair (R Q)
    have hlr := weightedFourier_integral_eq_of_hermitian hw hF
      (joint_hermitian_ae_weightedLevelTestFourier (adjoint (R Q)) ν[a])
      (joint_hermitian_ae_weightedLevelTestFourier (R Q) ν[a]) hl hr he
    have hL (z : ST) : weightedLevelTestFourier (adjoint (R Q)) z =
        𝓕 (fun x ↦ op (q Q) (z.1, x)) z.2 := by
      unfold weightedLevelTestFourier
      rw [show (fun x ↦ (adjoint (R Q) (z.1, x) : ℂ)) = _ from
        funext fun x ↦ hAdj (R Q) (z.1, x)]
    simp only [hL] at hl hlr
    exact ⟨hl, hr, hlr⟩
  obtain ⟨hl₁, hr₁, h₁⟩ := htest Complex.reCLM
  obtain ⟨hl₂, hr₂, h₂⟩ := htest Complex.imCLM
  rw [integral_split_pair (os hp) (oc hpc) (os (qs _)) (oc (qc _)) (os (qs _)) (oc (qc _))
      ht hl₁ hl₂, integral_split_pair hp hpc (qs _) (qc _) (qs _) (qc _) hs hr₁ hr₂, h₁, h₂]


/-- Fourier compact-test duality for the actual wave and potential gives the
physical weak equation used to localize the temporal Fourier profiles.
Each of its three time integrands is integrable. -/
theorem weighted_level_physical_weak_equation
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ V)
    {C : ℝ → ℂ} {P : ℝ → 𝓢(Space, ℂ)}
    (hpot : ∀ t x, backwardBesselPhysicalCoefficient (C t) (P t) x = (V (t, x) : ℂ))
    {w F : ST → ℂ}
    (hw : MemLp w 2 (sourceTailMeasure a))
    (hF : MemLp (sourceHnegOneProfile F) 2 (sourceTailMeasure a))
    (hpair : ∀ (p : ST → ℂ), ContDiff ℝ ∞ p → HasCompactSupport p →
      tsupport p ⊆ Ioi a ×ˢ Ω →
      (∫ z : ST, w z * conj (𝓕 (fun x ↦ op p (z.1, x)) z.2) ∂sourceTailMeasure a) =
        ∫ z : ST, F z * conj (𝓕 (fun x ↦ p (z.1, x)) z.2) ∂sourceTailMeasure a)
    (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hps : tsupport p ⊆ Ioi a ×ˢ Ω) :
    let w₀ := jointSpatialSlice w
    let F₀ := jointSpatialSlice (sourceHnegOneProfile F)
    let W := fun t ↦ backwardBesselReconstruct 0 (w₀ t)
      (backwardTestWave_schwartzSlice hB hc hd hp hpc t)
    let srcTest := fun t ↦ physicalHnegOneSlice (F₀ t) (weightedPhysicalTestSlice p hp hpc t)
    let U := fun t ↦ backwardBesselReconstruct (-2)
      (backwardBesselCoefficient (-2) (C t) (P t) (backwardBesselLower 2 (w₀ t)))
      (weightedPhysicalTestSlice p hp hpc t)
    Integrable W ν[a] ∧ Integrable srcTest ν[a] ∧ Integrable U ν[a] ∧
      (∫ t, W t ∂ν[a]) = ∫ t, (srcTest t - U t) ∂ν[a] := by
  intro w₀ F₀ W srcTest U
  let r : ST → ℂ := fun z ↦ conj (p z)
  have hr := contDiff_weightedPhysicalTest_conj hp
  have hrc := hasCompactSupport_weightedPhysicalTest_conj hpc
  have hrs : tsupport r ⊆ Ioi a ×ˢ Ω := by
    change closure (Function.support r) ⊆ _
    rw [(conj_backward_test hp).2]
    exact hps
  let k : ST → ℂ := fun z ↦ V z • r z
  have hks : ContDiff ℝ ∞ k := hV.smul hr
  have hkc : HasCompactSupport k := hrc.smul_left (f := V)
  have hws := contDiff_backwardTestWave hB hc hd hr
  have hwc := hasCompactSupport_backwardTestWave B c d hrc
  have hW := integral_level_field_test hw hws hwc
    (backwardTestWave_schwartzSlice hB hc hd hp hpc) (fun t x ↦ by
      rw [backwardTestWave_schwartzSlice_apply, backwardTestWave_conj]
      exact (starRingEnd_self_apply _).symm)
  have hS := integral_level_source_test hF hr hrc (weightedPhysicalTestSlice p hp hpc)
    (fun t x ↦ by rw [weightedPhysicalTestSlice_apply]; exact (starRingEnd_self_apply _).symm)
  let m (t : ℝ) := backwardBesselPhysicalCoefficient (C t) (P t)
  have hm (t : ℝ) : (m t).HasTemperateGrowth :=
    (Function.HasTemperateGrowth.const (C t)).add (𝓕⁻ (P t) : 𝓢(Space, ℂ)).hasTemperateGrowth
  let Q (t : ℝ) := SchwartzMap.smulLeftCLM ℂ (m t) (weightedPhysicalTestSlice p hp hpc t)
  have hQ (t x) : Q t x = conj (k (t, x)) := by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hm t), smul_eq_mul, weightedPhysicalTestSlice_apply]
    change m t x * p (t, x) = conj (V (t, x) • conj (p (t, x)))
    rw [show m t x = (V (t, x) : ℂ) from hpot t x]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  obtain ⟨hUi, hUeq⟩ := integral_level_field_test hw hks hkc Q hQ
  have hUform (t : ℝ) : U t = backwardBesselReconstruct 0 (w₀ t) (Q t) := by
    change backwardBesselReconstruct (-2)
      (backwardBesselCoefficient (-2) (C t) (P t) (backwardBesselLower 2 (w₀ t))) _ = _
    have hb := backwardBesselReconstruct_coefficient (-2) (C t) (P t) (backwardBesselLower 2 (w₀ t))
    simp only [Int.cast_neg, Int.cast_ofNat] at hb
    have hl := backwardBesselReconstruct_lower 0 2 (w₀ t)
    norm_num at hl
    rw [hb, hl, TemperedDistribution.smulLeftCLM_apply_apply]
  change Integrable (fun t ↦ backwardBesselReconstruct 0 (w₀ t) (Q t)) ν[a] at hUi
  conv at hUeq => lhs; change ∫ t, backwardBesselReconstruct 0 (w₀ t) (Q t) ∂ν[a]
  simp_rw [← hUform] at hUi hUeq
  refine ⟨hW.1, hS.1, hUi, ?_⟩
  have he := hpair r hr hrc hrs
  have hsum (z : ST) : 𝓕 (fun x ↦ op r (z.1, x)) z.2 =
      𝓕 (fun x ↦ wave r (z.1, x)) z.2 + 𝓕 (fun x ↦ k (z.1, x)) z.2 := by
    let A := weightedPhysicalTestSlice (op r) (hws.add hks) (hwc.add hkc) z.1
    let B := weightedPhysicalTestSlice (wave r) hws hwc z.1
    let D := weightedPhysicalTestSlice k hks hkc z.1
    have hA : A = B + D := SchwartzMap.ext fun _ ↦ rfl
    change (𝓕 A : 𝓢(Space, ℂ)) z.2 = (𝓕 B : 𝓢(Space, ℂ)) z.2 + (𝓕 D : 𝓢(Space, ℂ)) z.2
    rw [hA, FourierTransform.fourier_add]
    rfl
  have hi₁ : Integrable (fun z : ST ↦ w z * conj (𝓕 (fun x ↦ wave r (z.1, x)) z.2))
      (sourceTailMeasure a) := by simpa only [zpow_zero, one_smul] using compact_fourier_pair hws hwc hw 0 (by decide)
  have hi₂ : Integrable (fun z : ST ↦ w z * conj (𝓕 (fun x ↦ k (z.1, x)) z.2))
      (sourceTailMeasure a) := by simpa only [zpow_zero, one_smul] using compact_fourier_pair hks hkc hw 0 (by decide)
  simp_rw [hsum, map_add, mul_add] at he
  rw [integral_add hi₁ hi₂, ← hW.2, ← hUeq, ← hS.2] at he
  rw [integral_sub hS.1 hUi, ← he, add_sub_cancel_right]

end Physical

local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i
local notation "β[" v "," t "]" => (fun i ↦ TemporalCoefficientSlice.ofFamily (v i) t)
local notation "βt[" v "," t "]" => (fun i ↦ TemporalCoefficientSlice.ofFamilyDeriv (v i) t)
local notation "metric[" m "," t "]" => (fun i j ↦ TemporalCoefficientSlice.ofFamily (m i j) t)
local notation "coeff₁[" b "," v "]" => (fun j t ↦ temporalT1Coefficients b β[v,t] j)
local notation "coeffd[" v "]" => (fun j t ↦ temporalDtT1Coefficients βt[v,t] j)
local notation "coeff₂[" b "," v "," m "," W "," P "]" =>
  (fun j t ↦ temporalT2Coefficients b β[v,t] βt[v,t] metric[m,t]
    (TemporalCoefficientSlice.mk (W t) (P t)) j)
local notation "Terms[" is "," C "," hc "," hp "]" =>
  (fun j ↦ temporalExactFourierTerm (is j) (fun t ↦ TemporalCoefficientSlice.constant (C j t))
    (fun t ↦ TemporalCoefficientSlice.profile (C j t)) (hc j) (hp j))


/-- On the same tail, the weighted level inverse at baseline `100 * δ`
satisfies the temporal estimate's Bochner identity for the exact localized
Fourier fields. The input is a real source, expressed by Hermitian symmetry.
The pairing premise is the compact-test equality returned by the inverse. -/
theorem weighted_level_temporal_weak_second
    {a b h δ Cb : ℝ} {A t K : ℕ → ℝ} {Ω : Set Space}
    (hS : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hδ : 0 < δ) (ha : 0 ≤ a)
    (hL : ∀ x > a, 1 ≤ levelDelayLog h δ x)
    {B : ST → Space} {c : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (χ₁ : S) (hχ₁ : tsupport (χ₁ : Space → ℂ) ⊆ Ω)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → S} {W₀ : ST → ℝ} (V₀ : ℝ → ℝ)
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hU : Continuous (fun t ↦ (sourceScheduleScale h δ t ^ (2 : ℕ))⁻¹ * V₀ t))
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hhalf : ∀ t x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x e[i]) / 2 - b)
    (hhalfDeriv : ∀ t x, fderiv ℝ c (t, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) (1, 0)) i) x e[i]) / 2)
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ t x, backwardBesselPhysicalCoefficient (Wconst t) (Vprofile t) x = (W₀ (t, x) : ℂ))
    (hc₁ : ∀ j, Measurable (fun t ↦ (coeff₁[b,v] j t).constant))
    (hp₁ : ∀ j, Measurable (fun z : ST ↦ (coeff₁[b,v] j z.1).profile z.2))
    (hcd : ∀ j, Measurable (fun t ↦ (coeffd[v] j t).constant))
    (hpd : ∀ j, Measurable (fun z : ST ↦ (coeffd[v] j z.1).profile z.2))
    (hc₂ : ∀ j, Measurable (fun t ↦ (coeff₂[b,v,m,Wconst,Vprofile] j t).constant))
    (hp₂ : ∀ j, Measurable (fun z : ST ↦ (coeff₂[b,v,m,Wconst,Vprofile] j z.1).profile z.2))
    (hV : ContDiff ℝ ∞ (fun z : ST ↦ W₀ z +
      (sourceScheduleScale h δ z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1))
    (G : E[a] →L[ℝ] E[a])
    (hComm : ∀ f, G (jointConjReflection ν[a] f) = jointConjReflection ν[a] (G f))
    {FF : ST → ℂ}
    (hF : MemLp (sourceX0Profile (sourceScheduleScale h δ)
      (weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb⁻¹) FF) 2 (sourceTailMeasure a))
    (hReal : joint_hermitian_ae (sourceTailMeasure a) FF) :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ W₀ z + (H z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1
    let Wplus := weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb⁻¹
    let Wminus := weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb
    let f := hF.toLp (sourceX0Profile H Wplus FF)
    let wF : ST → ℂ := fun z ↦ (Wminus z)⁻¹ • G f z
    let adjoint := weightedLevelWaveAdjoint (Set.prod (Ioi a) Ω) (V := V) hB hc hd
    (∀ p : weightedLevelCompactTests (Set.prod (Ioi a) Ω),
      let lhs := fun z ↦ wF z * conj (weightedLevelTestFourier (adjoint p) z)
      let rhs := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z) *
        conj (weightedLevelTestFourier (p : ST → ℝ) z)
      Integrable lhs (sourceTailMeasure a) ∧ Integrable rhs (sourceTailMeasure a) ∧
        (∫ z, (lhs z).re ∂sourceTailMeasure a) = ∫ z, (rhs z).re ∂sourceTailMeasure a) →
    let T₁ := Terms[temporalT1Derivatives,coeff₁[b,v],hc₁,hp₁]
    let dtT₁ := Terms[temporalT1Derivatives,coeffd[v],hcd,hpd]
    let T₂ := Terms[temporalT2Derivatives,coeff₂[b,v,m,Wconst,Vprofile],hc₂,hp₂]
    let cutoff := temporalPhysicalCutoffCoefficient χ₁
    let gF := cutoff.applyCutoff wF
    let h₁F := -cutoff.applyCutoff (temporalFourierOperator Finset.univ T₁ wF)
    let h₂F := cutoff.applyCutoff (FF + temporalFourierOperator Finset.univ dtT₁ wF -
      temporalFourierOperator Finset.univ T₂ wF - temporalEquationPotential H V₀ wF)
    let g := chart[gF]
    let h₁ := chart[h₁F]
    let h₂ := chart[h₂F]
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ x, deriv (deriv φ) x • g x) + (∫ x, deriv φ x • h₁ x) = ∫ x, φ x • h₂ x := by
  intro H V Wplus Wminus f wF adjoint hPair
  have hγ : 0 ≤ 100 * δ := mul_nonneg (by norm_num) hδ.le
  have hLate (x : ℝ) (hx : a < x) : 0 < levelDelayLog h δ x := zero_lt_one.trans_le (hL x hx)
  have hfRep : (fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z)
      =ᵐ[sourceTailMeasure a] FF := by
    exact weighted_level_temporal_source_decode hS hLate hF
  have hfReal : joint_hermitian_ae (sourceTailMeasure a) f := by
    let M (z : ST) := sourceTimeWeight H z.1 * (Wplus z * (japaneseBracket z.2)⁻¹)
    have he (z : ST) : sourceX0Profile H Wplus FF z = M z • FF z :=
      (mul_smul (sourceTimeWeight H z.1) (Wplus z * (japaneseBracket z.2)⁻¹) (FF z)).symm
    have hEven (z : ST) : M (z.1, -z.2) = M z := by
      simp only [M, Wplus, weightedLevelFrequencyWeight_even, japaneseBracket_neg]
    exact (hReal.smul_even (ae_of_all _ hEven)).congr
      (hF.coeFn_toLp.mono fun z hz ↦ (hz.trans (he z)).symm)
  have hwReal : joint_hermitian_ae (sourceTailMeasure a) wF :=
    (weightedFourier_decode_hermitian hComm
      (measurable_weightedLevelFrequencyWeight ht hS K (100 * δ) h δ Cb).inv.aemeasurable
      (ae_of_all _ fun z ↦ congrArg Inv.inv
        (weightedLevelFrequencyWeight_even hS t K (100 * δ) h δ Cb z)) hfReal).2
  have hwLp : MemLp wF 2 (sourceTailMeasure a) :=
    (memLp_sourceMinusWeight_decode (K := K) (C := Cb) (h := h) ht hA hS hγ hδ.le ha (G f)).1
  have hFLp : MemLp (sourceHnegOneProfile FF) 2 (sourceTailMeasure a) := by
    have heq : sourceX0Decode H Wplus (⇑f) =ᵐ[sourceTailMeasure a]
        fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z := by
      filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
      rw [weightedFourierSourceReciprocal_eq_inv Wplus z (hLate _ hz).le]
      change (sourceTimeWeight H z.1 * (Wplus z * (japaneseBracket z.2)⁻¹))⁻¹ • f z =
        (sourceTimeWeight H z.1 * Wplus z * (japaneseBracket z.2)⁻¹)⁻¹ • f z
      rw [mul_assoc]
    have hdec := heq.trans hfRep
    have hh := (memLp_sourceHnegOneProfile_sourceX0Decode (K := K) (C := Cb)
      ht hA hS hγ hδ.le ha hL f).1
    exact hh.ae_eq (hdec.mono fun z hz ↦ congrArg ((japaneseBracket z.2)⁻¹ • ·) hz)
  have hfull (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
      (hps : tsupport p ⊆ Ioi a ×ˢ Ω) :=
    weighted_level_complex_adjoint_pairing hB hc hd hV adjoint
      (weightedLevelWaveAdjoint_apply hB hc hd) hwReal hReal
      (fun v ↦ by
        obtain ⟨hl, hr, he⟩ := hPair v
        have hcongr := hfRep.mono fun z hz ↦ congrArg
          (fun k : ℂ ↦ k * conj (weightedLevelTestFourier (v : ST → ℝ) z)) hz
        exact ⟨hl, hr.congr hcongr, he.trans (integral_congr_ae
          (hcongr.mono fun z hz ↦ congrArg Complex.re hz))⟩)
      hp hpc hps
  have hpot (x : ℝ) (y : Space) :
      backwardBesselPhysicalCoefficient
        (Wconst x + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) (Vprofile x) y =
        (V (x, y) : ℂ) := by
    change (Wconst x + (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ)) +
      (𝓕⁻ (Vprofile x) : S) y = _
    rw [add_right_comm]
    change backwardBesselPhysicalCoefficient (Wconst x) (Vprofile x) y +
      (((H x ^ (2 : ℕ))⁻¹ * V₀ x : ℝ) : ℂ) = _
    rw [hW]
    exact (Complex.ofReal_add _ _).symm
  have hw := memLp_jointSpatialSlice hwLp
  have hF₀ := memLp_jointSpatialSlice hFLp
  have hFF₀ : ∀ᵐ x ∂ν[a], ⇑(jointSpatialSlice (sourceHnegOneProfile FF) x) =ᵐ[volume]
      fun ξ ↦ ((japaneseBracket ξ ^ (-1 : ℤ) : ℝ) : ℂ) * FF (x, ξ) := by
    simpa only [sourceHnegOneProfile, zpow_neg, zpow_one, Complex.real_smul] using hF₀.2.1
  exact temporal_physical_weak_second v m χ₁ hχ₁ H V₀ hWconst hVprofile hU hB hc hd
    hmatch hmatchDeriv hhalf hhalfDeriv hmetric hW
    (hc₁ := hc₁) (hp₁ := hp₁) (hcd := hcd) (hpd := hpd) (hc₂ := hc₂) (hp₂ := hp₂)
    (hw.1.locallyIntegrable (by norm_num)) (hF₀.1.locallyIntegrable (by norm_num))
    hw.2.1 hFF₀ (fun p hp hpc hps ↦
      (weighted_level_physical_weak_equation hB hc hd hV hpot hwLp hFLp hfull p hp hpc hps).2.2.2)

end NLW
