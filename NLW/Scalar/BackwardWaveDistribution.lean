module

public import NLW.Scalar.BackwardWaveOutput

import all NLW.Scalar.BackwardSlope
import all NLW.Scalar.AdjointPair
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Spacetime moments of the closed backward wave graph -/

public section

noncomputable section

open Filter Set MeasureTheory FourierTransform
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space

local instance : (volume : Measure ST).IsAddHaarMeasure := by
  change ((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure
  infer_instance

section Moments

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
local notation "L²" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "W" => backwardWaveWeight h δ γ A t

variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)

private def inverseWeightedWaveTest (U : ℤ → ℝ → ℝ) (loss : ℤ) (ψ : ST → ℂ) (q : ST) : ℂ :=
  (backwardTotalWeight U loss q)⁻¹ • backwardWaveSpatialFourier ψ q

include hh hδ ht hA ha in
private theorem memLp_inverseWeightedWaveTest {ψ : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {loss : ℤ} (hloss : loss ≤ 1) :
    MemLp (inverseWeightedWaveTest W loss ψ) 2 (backwardSourceMeasure a) := by
  have hmin : (4, 20) ∈ backwardWavePairs := by simp [backwardWavePairs]
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ) (A := A) (t := t) hh hδ ha
  have hm := memLp_weighted_spatial_fourier_wave hψ hψc a
    ((measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hA 20).inv)
    (((contDiffOn_backwardWaveWeight (γ := γ) hh hδ ht hA (l := 20)).continuousOn.mono
      (fun s hs ↦ ha.trans_le hs)).inv₀
        (fun s hs ↦ (backwardWaveWeight_pos hh hδ (ha.trans_le hs)).ne'))
    (show loss - 4 ≤ 4 by omega)
  refine hm.mono ?_ ?_
  · exact ((measurable_backwardTotalWeight
      (fun p _ ↦ measurable_backwardWaveWeight ht hA p.2)).inv.smul
        (measurable_backwardWaveSpatialFourier hψ hψc)).aestronglyMeasurable
  · filter_upwards [hpos] with q hq
    have hle : backwardCoordinateWeight W loss (4, 20) q ≤ backwardTotalWeight W loss q :=
      Finset.single_le_sum (f := fun p ↦ backwardCoordinateWeight W loss p q)
        (fun p hp ↦ mul_nonneg (hq p hp).le
        (zpow_nonneg (japaneseBracket_pos _).le _)) hmin
    have hp : 0 < backwardCoordinateWeight W loss (4, 20) q :=
      mul_pos (hq _ hmin) (zpow_pos (japaneseBracket_pos _) _)
    have he : (backwardCoordinateWeight W loss (4, 20) q)⁻¹ =
        (W 20 q.1)⁻¹ * japaneseBracket q.2 ^ (loss - 4) := by
      rw [backwardCoordinateWeight, mul_inv, ← zpow_neg, neg_sub]
    have hi := inv_anti₀ hp hle
    rw [he] at hi
    simp only [inverseWeightedWaveTest, Pi.inv_apply, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hp.le.trans hle)),
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hq _ hmin).le)
        (zpow_nonneg (japaneseBracket_pos _).le _))]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

/-- An encoded spacetime moment is continuous in the tail source Hilbert space.
The inverse weight is applied to the Fourier transform of the compact test. -/
def backwardWaveMoment {ψ : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {loss : ℤ} (hloss : loss ≤ 1) : L² →L[ℂ] ℂ :=
  innerSL ℂ ((memLp_inverseWeightedWaveTest hh hδ ht hA ha hψ hψc hloss).toLp
    (inverseWeightedWaveTest W loss ψ))

local notation "moment" => backwardWaveMoment (γ := γ) hh hδ ht hA ha

/-- An arbitrary encoded vector has an integrable spacetime Fourier pairing with
each compact test. The moment is the pairing against the decoded profile. -/
theorem backwardWaveMoment_eq_integral_decode {ψ : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) {loss : ℤ} (hloss : loss ≤ 1) (u : L²) :
    Integrable (fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q)
      (backwardDecode W loss u q)) (backwardSourceMeasure a) ∧
      moment hψ hψc hloss u = ∫ q, inner ℂ (backwardWaveSpatialFourier ψ q)
        (backwardDecode W loss u q) ∂backwardSourceMeasure a := by
  let v : L² := (memLp_inverseWeightedWaveTest (γ := γ) hh hδ ht hA ha hψ hψc hloss).toLp
    (inverseWeightedWaveTest W loss ψ)
  have hv : (v : ST → ℂ) =ᵐ[backwardSourceMeasure a] inverseWeightedWaveTest W loss ψ :=
    (memLp_inverseWeightedWaveTest hh hδ ht hA ha hψ hψc hloss).coeFn_toLp
  have he : (fun q ↦ inner ℂ (v q) (u q)) =ᵐ[backwardSourceMeasure a]
      fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (backwardDecode W loss u q) := by
    filter_upwards [hv] with q hq
    simp only [hq, inverseWeightedWaveTest, backwardDecode, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_real_left, inner_smul_real_right]
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) v u).congr he, ?_⟩
  change inner ℂ v u = _
  rw [L2.inner_def, integral_congr_ae he]

private def spacetimeSchwartzSlice {F : ST → ℂ} (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (s : ℝ) : 𝓢(Space, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact (hFc.image continuous_snd)
    (fun x hx ↦ ⟨(s, x), subset_tsupport F hx, rfl⟩)).toSchwartzMap
      (hF.comp (contDiff_const.prodMk contDiff_id))

/-- On the encoding of a compact smooth spacetime function, the Fourier moment
is the ordinary physical pairing on the tail. -/
theorem backwardWaveMoment_of_encoding {ψ F : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) (hF : ContDiff ℝ ∞ F) (hFc : HasCompactSupport F)
    {loss : ℤ} (hloss : loss ≤ 1) {u : L²}
    (hu : (u : ST → ℂ) =ᵐ[backwardSourceMeasure a]
      backwardEncode W loss (backwardWaveSpatialFourier F)) :
    moment hψ hψc hloss u = ∫ q, inner ℂ (ψ q) (F q) ∂backwardSourceMeasure a := by
  let v : L² := (memLp_inverseWeightedWaveTest (γ := γ) hh hδ ht hA ha hψ hψc hloss).toLp
    (inverseWeightedWaveTest W loss ψ)
  have hv : (v : ST → ℂ) =ᵐ[backwardSourceMeasure a] inverseWeightedWaveTest W loss ψ :=
    (memLp_inverseWeightedWaveTest hh hδ ht hA ha hψ hψc hloss).coeFn_toLp
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ) (A := A) (t := t) hh hδ ha
  have heq : (fun q ↦ inner ℂ (v q) (u q)) =ᵐ[backwardSourceMeasure a]
      fun q ↦ inner ℂ (backwardWaveSpatialFourier ψ q) (backwardWaveSpatialFourier F q) := by
    filter_upwards [hu, hv, hpos] with q huq hvq hq
    simp only [huq, hvq, backwardEncode, inverseWeightedWaveTest,
      RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left, inner_smul_real_right]
    simp only [RCLike.ofReal_eq_complex_ofReal, smul_smul, Complex.ofReal_inv]
    rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (backwardTotalWeight_pos hq).ne'),
      one_smul]
  have hi := (L2.integrable_inner (𝕜 := ℂ) v u).congr heq
  have hp : Integrable (fun q : ST ↦ inner ℂ (ψ q) (F q)) (backwardSourceMeasure a) := by
    apply Integrable.mono_measure _ Measure.restrict_le_self
    have hcont : Continuous (fun q : ST ↦ inner ℂ (ψ q) (F q)) :=
      hψ.continuous.inner hF.continuous
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψc
        (fun q hq ↦ subset_tsupport ψ (fun hn ↦ hq (show inner ℂ (ψ q) (F q) = 0 by
          rw [hn, inner_zero_left]))))
  change inner ℂ v u = _
  rw [L2.inner_def, integral_congr_ae heq]
  have hμ : backwardSourceMeasure a = (volume.restrict (Ioi a)).prod (volume : Measure Space) := by
    change volume.restrict (Ioi a ×ˢ univ) = _
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  rw [hμ] at hi hp ⊢
  rw [integral_prod _ hi, integral_prod _ hp]
  apply integral_congr_ae
  refine ae_of_all _ fun s ↦ ?_
  exact SchwartzMap.integral_inner_fourier_fourier
    (spacetimeSchwartzSlice hψ hψc s) (spacetimeSchwartzSlice hF hFc s)

private theorem integral_tail_inner_time {ψ z : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hz : ContDiff ℝ ∞ z) (hψc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    (∫ q, inner ℂ (ψ q) (backwardWavePhysicalTimeDerivative z q) ∂backwardSourceMeasure a) =
      -(∫ q, inner ℂ (backwardWavePhysicalTimeDerivative ψ q) (z q)
        ∂backwardSourceMeasure a) := by
  have h₀ : ∀ q ∉ Ioi a ×ˢ (univ : Set Space), ψ q = 0 :=
    fun q hq ↦ by
      by_contra hn
      exact hq (hsupp (subset_tsupport ψ hn))
  have h₁ (q : ST) (hq : q ∉ Ioi a ×ˢ (univ : Set Space)) :
      backwardWavePhysicalTimeDerivative ψ q = 0 := by
    rw [backwardWavePhysicalTimeDerivative, fderiv_of_notMem_tsupport ℝ (fun h ↦ hq (hsupp h))]
    rfl
  change (∫ q in Ioi a ×ˢ univ, inner ℂ (ψ q) (backwardWavePhysicalTimeDerivative z q)) =
    -(∫ q in Ioi a ×ˢ univ, inner ℂ (backwardWavePhysicalTimeDerivative ψ q) (z q))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq ↦ by rw [h₀ q hq, inner_zero_left]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq ↦ by rw [h₁ q hq, inner_zero_left])]
  let ψbar : ST → ℂ := fun q ↦ star (ψ q)
  have hψbar : ContDiff ℝ ∞ ψbar := Complex.conjCLE.contDiff.comp hψ
  have hψbarc : HasCompactSupport ψbar := hψc.comp_left (by simp)
  have hder (q : ST) : fderiv ℝ ψbar q (1, 0) = star (backwardWavePhysicalTimeDerivative ψ q) :=
    congrArg (fun L : ST →L[ℝ] ℂ ↦ L (1, 0)) (Complex.conjCLE.comp_fderiv (f := ψ) (x := q))
  have hdf (f : ST → ℂ) (hf : ContDiff ℝ ∞ f) :
      Continuous (fun q ↦ fderiv ℝ f q (1, 0)) := by
    have hd : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ f q (1, 0)) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    exact hd.continuous
  have hA : Integrable (fun q ↦ fderiv ℝ ψbar q (1, 0) * z q) :=
    ((hdf _ hψbar).mul hz.continuous).integrable_of_hasCompactSupport
      (hψbarc.fderiv_apply ℝ (1, 0)).mul_right
  have hB : Integrable (fun q ↦ ψbar q * fderiv ℝ z q (1, 0)) :=
    (hψbar.continuous.mul (hdf _ hz)).integrable_of_hasCompactSupport hψbarc.mul_right
  have hC : Integrable (fun q ↦ ψbar q * z q) :=
    (hψbar.continuous.mul hz.continuous).integrable_of_hasCompactSupport hψbarc.mul_right
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hA hB hC
    (fun q _ ↦ hψbar.differentiable (by simp) q) (fun q _ ↦ hz.differentiable (by simp) q)
  simp only [RCLike.inner_apply']
  change (∫ q, ψbar q * fderiv ℝ z q (1, 0)) =
    -(∫ q, star (backwardWavePhysicalTimeDerivative ψ q) * z q)
  simp only [← hder]
  exact hparts

variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "Ttest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha

/-- The time-derivative relation of the closed encoded wave graph, tested against a
smooth compact physical test supported in the open source tail. -/
theorem backwardWaveMoment_time_of_graph {G : L² →L[ℝ] (L² × L²)}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, Ttest z)))) = (fun y ↦ G y).graph)
    (y : L²) {ψ : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    moment hψ hψc (loss := 1) le_rfl (G y).2 =
      -(moment ((hψ.fderiv_right (by simp)).clm_apply contDiff_const)
        (hψc.fderiv_apply ℝ (1, 0)) (loss := 0) zero_le_one (G y).1) := by
  have hψt : ContDiff ℝ ∞ (backwardWavePhysicalTimeDerivative ψ) :=
    (hψ.fderiv_right (by simp)).clm_apply contDiff_const
  have hψtc : HasCompactSupport (backwardWavePhysicalTimeDerivative ψ) :=
    hψc.fderiv_apply ℝ (1, 0)
  let F := moment hψ hψc (loss := 1) le_rfl
  let H := moment hψt hψtc (loss := 0) zero_le_one
  let S : Set (L² × (L² × L²)) := {p | F p.2.2 = -H p.2.1}
  have hclosed : IsClosed S := isClosed_eq (F.continuous.comp (continuous_snd.comp continuous_snd))
    ((H.continuous.comp (continuous_fst.comp continuous_snd)).neg)
  have hsubset : range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, Ttest z))) ⊆ S := by
    rintro _ ⟨z, rfl⟩
    have hzt : ContDiff ℝ ∞ (backwardWavePhysicalTimeDerivative z) :=
      (z.property.1.fderiv_right (by simp)).clm_apply contDiff_const
    have hztc : HasCompactSupport (backwardWavePhysicalTimeDerivative z) :=
      z.property.2.fderiv_apply ℝ (1, 0)
    change F (Ttest z) = -H (Ztest z)
    rw [show F (Ttest z) = _ from backwardWaveMoment_of_encoding hh hδ ht hA ha hψ hψc hzt hztc le_rfl
      (backwardWaveEncodedTimeDerivative_ae hh hδ ht hA ha z),
      show H (Ztest z) = _ from backwardWaveMoment_of_encoding hh hδ ht hA ha hψt hψtc
        z.property.1 z.property.2 zero_le_one (backwardWaveEncodedField_ae hh hδ ht hA ha z)]
    exact integral_tail_inner_time hψ z.property.1 hψc hsupp
  have hy : (y, G y) ∈ closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, Ttest z)))) := by
    rw [hgraph]
    rfl
  exact closure_minimal hsubset hclosed hy

end Moments

section Transpose

local notation "CT" => ScalarCoordinates 3
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i

private def coordToWave : CT ≃L[ℝ] ST :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm

private theorem coordToWave_time (p : CT) : (coordToWave p).1 = p.1 := rfl

private theorem coordToWave_spatial (i : Fin 3) :
    coordToWave (scalarSpatialDirection i) = (0, e[i]) := by
  rw [EuclideanSpace.basisFun_apply, scalarSpatialDirection, coordToWave]
  rfl

private theorem fderiv_wave_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ST → F} (hf : Differentiable ℝ f) (p v : CT) :
    fderiv ℝ (f ∘ coordToWave) p v = fderiv ℝ f (coordToWave p) (coordToWave v) := by
  have h := ((hf (coordToWave p)).hasFDerivAt.comp p
    coordToWave.toContinuousLinearMap.hasFDerivAt).fderiv
  exact congrArg (fun D : CT →L[ℝ] F ↦ D v) h

private theorem coordinate_shiftedTransport (B : ST → Space) {b : ℝ} {z : ST → ℂ}
    (hB : Differentiable ℝ B) (hz : Differentiable ℝ z) :
    scalarTransport (fun i p ↦ B (coordToWave p) i) (z ∘ coordToWave) - b • (z ∘ coordToWave) =
      backwardShiftedTransport B (backwardHalfDivergenceShift B b) z ∘ coordToWave := by
  funext p
  let q := coordToWave p
  have hBi (i : Fin 3) : Differentiable ℝ (fun q ↦ B q i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp hB
  have hbd (i : Fin 3) :
      fderiv ℝ (fun q ↦ B q i) q (0, e[i]) = (fderiv ℝ B q (0, e[i])) i :=
    congrArg (fun D : ST →L[ℝ] ℝ ↦ D (0, e[i]))
      (((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp q (hB q).hasFDerivAt).fderiv)
  have hbasis : ∑ i : Fin 3, B q i • e[i] = B q :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.sum_repr (B q)
  have hsum : ∑ i : Fin 3, B q i • fderiv ℝ z q (0, e[i]) = fderiv ℝ z q (0, B q) := by
    have hv : (∑ i : Fin 3, B q i • ((0, e[i]) : ST)) = (0, B q) := by
      calc
        _ = (ContinuousLinearMap.inr ℝ ℝ Space) (∑ i : Fin 3, B q i • e[i]) := by
          simp only [map_sum, map_smul]
          rfl
        _ = _ := congrArg (ContinuousLinearMap.inr ℝ ℝ Space) hbasis
    rw [← hv, map_sum]
    simp only [map_smul]
  have hb' (i : Fin 3) : DifferentiableAt ℝ (fun p ↦ B (coordToWave p) i) p :=
    ((hBi i).comp coordToWave.differentiable).differentiableAt
  rw [Pi.sub_apply, Pi.smul_apply, scalarTransport_apply hb'
    (hz.comp coordToWave.differentiable).differentiableAt]
  simp only [fderiv_wave_coord hz, coordToWave_spatial, Function.comp_apply, backwardShiftedTransport,
    backwardHalfDivergenceShift, ← EuclideanSpace.basisFun_apply (Fin 3) ℝ]
  have hcoeff (i : Fin 3) : fderiv ℝ (fun p ↦ B (coordToWave p) i) p (scalarSpatialDirection i) =
      (fderiv ℝ B q (0, e[i])) i := by
    change fderiv ℝ ((fun q ↦ B q i) ∘ coordToWave) p (scalarSpatialDirection i) = _
    rw [fderiv_wave_coord (hBi i), coordToWave_spatial]
    exact hbd i
  simp only [hcoeff]
  change fderiv ℝ z q (1, 0) + (∑ i : Fin 3, B q i • fderiv ℝ z q (0, e[i])) +
      ((∑ i : Fin 3, (fderiv ℝ B q (0, e[i])) i) / 2) • z q - b • z q =
    fderiv ℝ z q (1, B q) + (((∑ i : Fin 3, (fderiv ℝ B q (0, e[i])) i) / 2) - b) • z q
  rw [hsum, show ((1 : ℝ), B q) = ((1 : ℝ), 0) + (0, B q) by simp, map_add, sub_smul,
    add_sub_assoc]

private theorem coordinate_divergence {d : Fin 3 → Fin 3 → ST → ℝ} {z : ST → ℂ}
    (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (hz : ContDiff ℝ ∞ z) :
    scalarDivergenceOperator (fun i j p ↦ d i j (coordToWave p)) (z ∘ coordToWave) =
      fun p ↦ -(∑ i : Fin 3, fderiv ℝ (fun q ↦ ∑ j : Fin 3, d i j q •
        fderiv ℝ z q (0, EuclideanSpace.single j 1)) (coordToWave p)
        (0, EuclideanSpace.single i 1)) := by
  let flux (i : Fin 3) (q : ST) :=
    ∑ j : Fin 3, d i j q • fderiv ℝ z q (0, EuclideanSpace.single j 1)
  have hflux (i : Fin 3) : ContDiff ℝ ∞ (flux i) :=
    ContDiff.sum fun j _ ↦ (hd i j).smul ((hz.fderiv_right (by simp)).clm_apply contDiff_const)
  have hcomp (i : Fin 3) :
      (∑ j : Fin 3, (fun p ↦ d i j (coordToWave p)) •
        fun p ↦ fderiv ℝ (z ∘ coordToWave) p (scalarSpatialDirection j)) =
      flux i ∘ coordToWave := by
    funext p
    simp only [Finset.sum_apply, Pi.smul_apply', fderiv_wave_coord (hz.differentiable (by simp)),
      coordToWave_spatial, EuclideanSpace.basisFun_apply, Function.comp_apply, flux]
  funext p
  simp only [scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hcomp, fderiv_wave_coord ((hflux i).differentiable (by simp)), coordToWave_spatial,
    EuclideanSpace.basisFun_apply]

private theorem coordinate_shiftedWave {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {z : ST → ℂ} (hz : ContDiff ℝ ∞ z) :
    scalarShiftedOperator (fun i p ↦ B (coordToWave p) i) (fun i j p ↦ d i j (coordToWave p))
        0 (-b) (z ∘ coordToWave) =
      backwardTestWave B (backwardHalfDivergenceShift B b) d z ∘ coordToWave := by
  let c := backwardHalfDivergenceShift B b
  have hT : ContDiff ℝ ∞ (backwardShiftedTransport B c z) :=
    ((hz.fderiv_right (by simp)).clm_apply (contDiff_const.prodMk hB)).add
      ((contDiff_backwardHalfDivergenceShift hB b).smul hz)
  have hshift {w : ST → ℂ} (hw : Differentiable ℝ w) :
      scalarTransport (fun i p ↦ B (coordToWave p) i) (w ∘ coordToWave) +
        (-b) • (w ∘ coordToWave) = backwardShiftedTransport B c w ∘ coordToWave := by
    rw [neg_smul, ← sub_eq_add_neg]
    exact coordinate_shiftedTransport B (hB.differentiable (by simp)) hw
  simp only [scalarShiftedOperator, hshift (hz.differentiable (by simp)),
    hshift (hT.differentiable (by simp)), coordinate_divergence hd hz, zero_smul, add_zero]
  rfl


private theorem coordToWave_measurePreserving :
    MeasurePreserving coordToWave (volume : Measure CT) (volume : Measure ST) := by
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin 3))

private theorem backwardTestWave_eq_zero_off_tsupport
    (B : ST → Space) (c : ST → ℝ) (d : Fin 3 → Fin 3 → ST → ℝ)
    {ψ : ST → ℂ} {q : ST} (hq : q ∉ tsupport ψ) :
    backwardTestWave B c d ψ q = 0 := by
  have h₀ (p : ST) (hp : p ∉ tsupport ψ) : ψ p = 0 := by
    by_contra hn
    exact hp (subset_tsupport ψ hn)
  have ht : tsupport (backwardShiftedTransport B c ψ) ⊆ tsupport ψ := by
    apply closure_minimal _ isClosed_closure
    intro p hp
    by_contra hn
    exact hp (by
      simp only [backwardShiftedTransport, fderiv_of_notMem_tsupport ℝ hn, h₀ p hn,
        zero_apply, smul_zero, add_zero])
  let flux (i : Fin 3) (p : ST) :=
    ∑ k : Fin 3, d i k p • fderiv ℝ ψ p (0, EuclideanSpace.single k 1)
  have hf (i : Fin 3) : tsupport (flux i) ⊆ tsupport ψ := by
    apply closure_minimal _ isClosed_closure
    intro p hp
    by_contra hn
    exact hp (by
      simp only [flux, fderiv_of_notMem_tsupport ℝ hn, zero_apply, smul_zero,
        Finset.sum_const_zero])
  have htq : q ∉ tsupport (backwardShiftedTransport B c ψ) := fun h ↦ hq (ht h)
  have htz : backwardShiftedTransport B c ψ q = 0 := by
    by_contra hn
    exact htq (subset_tsupport _ hn)
  unfold backwardTestWave
  change fderiv ℝ (backwardShiftedTransport B c ψ) q (1, B q) +
    c q • backwardShiftedTransport B c ψ q -
      (∑ i : Fin 3, fderiv ℝ (flux i) q (0, EuclideanSpace.single i 1)) = 0
  have hfq (i : Fin 3) : q ∉ tsupport (flux i) := fun h ↦ hq (hf i h)
  simp only [fderiv_of_notMem_tsupport ℝ htq, htz, zero_apply,
    fderiv_of_notMem_tsupport ℝ (hfq _), smul_zero, add_zero, sub_zero, Finset.sum_const_zero]

private theorem integral_tail_inner_wave {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (b a : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    {ψ z : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (hsupp : tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    (∫ q, inner ℂ (ψ q) (backwardTestWave B (backwardHalfDivergenceShift B b) d z q)
      ∂backwardSourceMeasure a) =
      ∫ q, inner ℂ (backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q) (z q)
        ∂backwardSourceMeasure a := by
  have h₀ (q : ST) (hq : q ∉ Ioi a ×ˢ (univ : Set Space)) : ψ q = 0 := by
    by_contra hn
    exact hq (hsupp (subset_tsupport ψ hn))
  have h₁ (q : ST) (hq : q ∉ Ioi a ×ˢ (univ : Set Space)) :
      backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q = 0 :=
    backwardTestWave_eq_zero_off_tsupport _ _ _ (fun h ↦ hq (hsupp h))
  change (∫ q in Ioi a ×ˢ univ, inner ℂ (ψ q) (backwardTestWave B (backwardHalfDivergenceShift B b) d z q)) =
    ∫ q in Ioi a ×ˢ univ, inner ℂ (backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q) (z q)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq ↦ by rw [h₀ q hq, inner_zero_left]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq ↦ by rw [h₁ q hq, inner_zero_left])]
  have hd' (i j : Fin 3) : ContDiff ℝ ∞ (fun p : CT ↦ d i j (coordToWave p)) :=
    (hd i j).comp coordToWave.contDiff
  have hB' (i : Fin 3) : ContDiff ℝ ∞ (fun p : CT ↦ B (coordToWave p) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hB.comp coordToWave.contDiff)
  have hs' (i j : Fin 3) : (fun p : CT ↦ d i j (coordToWave p)) = fun p ↦ d j i (coordToWave p) := by
    funext p
    exact hsym (coordToWave p).1 (coordToWave p).2 i j
  have hparts := integral_scalarShiftedOperator_mul_conj_eq (0 : CT → ℝ) continuous_zero hB' hd' hs'
    (hz.comp coordToWave.contDiff) (hzc.comp_homeomorph coordToWave.toHomeomorph)
    (hψ.comp coordToWave.contDiff) (hψc.comp_homeomorph coordToWave.toHomeomorph) (-b)
  rw [coordinate_shiftedWave b hB hd hz, coordinate_shiftedWave (-b) hB hd hψ] at hparts
  let e := coordToWave.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (volume : Measure CT) (volume : Measure ST) :=
    coordToWave_measurePreserving
  simp only [RCLike.inner_apply']
  have hₗ := he.integral_comp' (fun q ↦ star (ψ q) * backwardTestWave B (backwardHalfDivergenceShift B b) d z q)
  have hᵣ := he.integral_comp' (fun q ↦ star (backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q) * z q)
  change (∫ q : ST, star (ψ q) * backwardTestWave B (backwardHalfDivergenceShift B b) d z q) =
    ∫ q : ST, star (backwardTestWave B (backwardHalfDivergenceShift B (-b)) d ψ q) * z q
  rw [← hₗ, ← hᵣ]
  simp only [Function.comp_apply, mul_comm _ (star _)] at hparts
  exact hparts

end Transpose

section WaveMoment

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
local notation "L²" => Lp ℂ 2 (backwardSourceMeasure a)
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "Ttest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha
local notation "moment" => backwardWaveMoment (γ := γ) hh hδ ht hA ha
local notation "wave[" b "]" => backwardTestWave B (backwardHalfDivergenceShift B b) d

/-- The closed graph satisfies the weak backward wave equation on each compact
test supported in the open source tail. The transpose reverses the constant shift. -/
theorem backwardWaveMoment_wave_of_graph
    (hsym : ∀ s x i j, d i j (s, x) = d j i (s, x))
    {G : L² →L[ℝ] (L² × L²)}
    (hgraph : closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, Ttest z)))) = (fun y ↦ G y).graph)
    (y : L²) {ψ : ST → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hsupp : tsupport ψ ⊆ Ioi a ×ˢ (univ : Set Space)) :
    moment hψ hψc (loss := 1) le_rfl y =
      moment (contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB (-b)) hd hψ)
        (hasCompactSupport_backwardTestWave B (backwardHalfDivergenceShift B (-b)) d hψc)
        (loss := 0) zero_le_one (G y).1 := by
  have hψL : ContDiff ℝ ∞ (wave[-b] ψ) :=
    contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB (-b)) hd hψ
  have hψLc : HasCompactSupport (wave[-b] ψ) := hasCompactSupport_backwardTestWave _ _ _ hψc
  let F := moment hψ hψc (loss := 1) le_rfl
  let H := moment hψL hψLc (loss := 0) zero_le_one
  let S : Set (L² × (L² × L²)) := {p | F p.1 = H p.2.1}
  have hclosed : IsClosed S := isClosed_eq (F.continuous.comp continuous_fst)
    (H.continuous.comp (continuous_fst.comp continuous_snd))
  have hsubset : range (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, Ttest z))) ⊆ S := by
    rintro _ ⟨z, rfl⟩
    have hzL : ContDiff ℝ ∞ (wave[b] z) :=
      contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB b) hd z.property.1
    have hzLc : HasCompactSupport (wave[b] z) := hasCompactSupport_backwardTestWave _ _ _ z.property.2
    change F (Ltest z) = H (Ztest z)
    rw [show F (Ltest z) = _ from backwardWaveMoment_of_encoding hh hδ ht hA ha hψ hψc hzL hzLc le_rfl
      (backwardWaveEncodedRealLinear_ae hh hδ ht hA ha b hB hd z),
      show H (Ztest z) = _ from backwardWaveMoment_of_encoding hh hδ ht hA ha hψL hψLc
        z.property.1 z.property.2 zero_le_one (backwardWaveEncodedField_ae hh hδ ht hA ha z)]
    exact integral_tail_inner_wave b a hB hd hsym hψ hψc z.property.1 z.property.2 hsupp
  have hy : (y, G y) ∈ closure (range (fun z : backwardWaveTestSpace ↦
      (Ltest z, (Ztest z, Ttest z)))) := by
    rw [hgraph]
    rfl
  exact closure_minimal hsubset hclosed hy

end WaveMoment

end NLW
