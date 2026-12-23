module

public import NLW.Scalar.WeightedLowTemporal
public import NLW.Scalar.WeightedSourceLocal
public import NLW.Scalar.TemporalMovingCell

import NLW.Scalar.BackwardWaveRange
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Hermitian splitting of weighted Fourier data on a common time tail -/

public section

noncomputable section

namespace NLW

open Filter FourierTransform MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μ[" a "]" => Measure.prod (volume.restrict (Ioi a)) (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 μ[a]
local notation "J[" a "]" => jointConjReflection ν[a]

/-- The Hermitian real part of an encoded Fourier profile. -/
@[expose] def jointHermitianReal {a : ℝ} (f : E[a]) : E[a] :=
  (1 / 2 : ℝ) • (f + J[a] f)

/-- The Hermitian imaginary part of an encoded Fourier profile. -/
@[expose] def jointHermitianImag {a : ℝ} (f : E[a]) : E[a] :=
  (-Complex.I) • ((1 / 2 : ℝ) • (f - J[a] f))

/-- Conjugate reflection conjugates the scalar in complex multiplication. -/
theorem jointConjReflection_smul_complex {a : ℝ} (c : ℂ) (f : E[a]) :
    J[a] (c • f) = conj c • J[a] f := by
  apply Lp.ext
  filter_upwards [coeFn_jointConjReflection_ae (c • f), Lp.coeFn_smul (conj c) (J[a] f),
    coeFn_jointConjReflection_ae f,
    (measurePreserving_joint_frequency_neg ν[a]).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)]
    with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₄]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, h₃]

private theorem i_smul_neg_i_smul {a : ℝ} (f : E[a]) :
    Complex.I • ((-Complex.I) • f) = f := by
  rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- The real part belongs to the fixed subspace. -/
theorem jointConjReflection_jointHermitianReal {a : ℝ} (f : E[a]) :
    J[a] (jointHermitianReal f) = jointHermitianReal f := by
  simp only [jointHermitianReal, map_smul, map_add, jointConjReflection_involutive ν[a] f, add_comm]

/-- The imaginary part also belongs to the fixed subspace. -/
theorem jointConjReflection_jointHermitianImag {a : ℝ} (f : E[a]) :
    J[a] (jointHermitianImag f) = jointHermitianImag f := by
  rw [jointHermitianImag, jointConjReflection_smul_complex, map_neg, Complex.conj_I, neg_neg,
    map_smul, map_sub, jointConjReflection_involutive ν[a] f, ← neg_sub f (J[a] f),
    smul_neg, smul_neg, neg_smul]

/-- Recombining the two Hermitian parts recovers the original encoded profile. -/
theorem jointHermitianReal_add_I_smul_jointHermitianImag {a : ℝ} (f : E[a]) :
    jointHermitianReal f + Complex.I • jointHermitianImag f = f := by
  rw [jointHermitianReal, jointHermitianImag, i_smul_neg_i_smul, ← smul_add]
  rw [show f + J[a] f + (f - J[a] f) = f + f by abel, ← two_smul ℝ f, smul_smul]
  norm_num

/-- The fixed and anti-fixed spaces of conjugate reflection are orthogonal
for the real inner product, giving Pythagoras for the complex sum. -/
theorem norm_add_I_smul_sq_of_jointConjReflection_fixed {a : ℝ} {u v : E[a]}
    (hu : J[a] u = u) (hv : J[a] v = v) :
    ‖u + Complex.I • v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hv' : J[a] (Complex.I • v) = -(Complex.I • v) := by
    rw [jointConjReflection_smul_complex, Complex.conj_I, hv, neg_smul]
  have he := (J[a]).inner_map_map u (Complex.I • v)
  rw [hu, hv', inner_neg_right] at he
  have ho : inner ℝ u (Complex.I • v) = 0 := by linarith only [he]
  simp only [pow_two, norm_add_sq_eq_norm_sq_add_norm_sq_real ho, norm_smul, Complex.norm_I, one_mul]

/-- The Hermitian parts preserve the squared norm exactly. -/
theorem jointHermitian_norm_sq {a : ℝ} (f : E[a]) :
    ‖jointHermitianReal f‖ ^ 2 + ‖jointHermitianImag f‖ ^ 2 = ‖f‖ ^ 2 := by
  have he := norm_add_I_smul_sq_of_jointConjReflection_fixed
    (jointConjReflection_jointHermitianReal f) (jointConjReflection_jointHermitianImag f)
  rw [jointHermitianReal_add_I_smul_jointHermitianImag] at he
  exact he.symm

private theorem jointHermitianReal_add {a : ℝ} (f g : E[a]) :
    jointHermitianReal (f + g) = jointHermitianReal f + jointHermitianReal g := by
  simp only [jointHermitianReal, map_add, smul_add]
  abel

private theorem jointHermitianImag_add {a : ℝ} (f g : E[a]) :
    jointHermitianImag (f + g) = jointHermitianImag f + jointHermitianImag g := by
  simp only [jointHermitianImag, map_add, smul_add, smul_sub]
  abel

private theorem jointHermitianReal_smul {a : ℝ} (r : ℝ) (f : E[a]) :
    jointHermitianReal (r • f) = r • jointHermitianReal f := by
  rw [jointHermitianReal, map_smul, ← smul_add, smul_comm, ← jointHermitianReal]

private theorem jointHermitianImag_smul {a : ℝ} (r : ℝ) (f : E[a]) :
    jointHermitianImag (r • f) = r • jointHermitianImag f := by
  rw [jointHermitianImag, map_smul, ← smul_sub, smul_comm (1 / 2 : ℝ) r,
    smul_comm (-Complex.I) r, ← jointHermitianImag]

private theorem jointHermitianReal_I_smul {a : ℝ} (f : E[a]) :
    jointHermitianReal (Complex.I • f) = -jointHermitianImag f := by
  rw [jointHermitianReal, jointHermitianImag, jointConjReflection_smul_complex, Complex.conj_I,
    neg_smul, ← sub_eq_add_neg, ← smul_sub, smul_comm (1 / 2 : ℝ) Complex.I, neg_smul, neg_neg]

private theorem jointHermitianImag_I_smul {a : ℝ} (f : E[a]) :
    jointHermitianImag (Complex.I • f) = jointHermitianReal f := by
  rw [jointHermitianImag, jointHermitianReal, jointConjReflection_smul_complex, Complex.conj_I,
    neg_smul Complex.I (J[a] f), sub_neg_eq_add, ← smul_add, smul_comm (1 / 2 : ℝ) Complex.I,
    smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]

private theorem jointHermitianExtension_bound {a b : ℝ} (G : E[a] →L[ℝ] E[b])
    (hG : ∀ f, J[a] f = f → J[b] (G f) = G f) (f : E[a]) :
    ‖G (jointHermitianReal f) + Complex.I • G (jointHermitianImag f)‖ ≤ ‖G‖ * ‖f‖ := by
  have hT := norm_add_I_smul_sq_of_jointConjReflection_fixed
    (hG _ (jointConjReflection_jointHermitianReal f))
    (hG _ (jointConjReflection_jointHermitianImag f))
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  simp only [← pow_two]
  rw [hT, mul_pow, ← jointHermitian_norm_sq f, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm _) 2)

/-- Complexify the restriction of a real-linear map to Hermitian data. -/
def jointHermitianExtension {a b : ℝ} (G : E[a] →L[ℝ] E[b])
    (hG : ∀ f, J[a] f = f → J[b] (G f) = G f) : E[a] →L[ℂ] E[b] := by
  let T (f : E[a]) := G (jointHermitianReal f) + Complex.I • G (jointHermitianImag f)
  have hadd (f g : E[a]) : T (f + g) = T f + T g := by
    simp only [T, jointHermitianReal_add, jointHermitianImag_add, map_add, smul_add]
    abel
  have hreal (r : ℝ) (f : E[a]) : T (r • f) = r • T f := by
    simp only [T, jointHermitianReal_smul, jointHermitianImag_smul, map_smul, smul_add,
      smul_comm Complex.I r]
  have hI (f : E[a]) : T (Complex.I • f) = Complex.I • T f := by
    simp only [T, jointHermitianReal_I_smul, jointHermitianImag_I_smul, map_neg, smul_add,
      smul_smul, Complex.I_mul_I, neg_one_smul]
    abel
  let L : E[a] →ₗ[ℂ] E[b] :=
    { toFun := T
      map_add' := hadd
      map_smul' := fun c f ↦ by
        change T (c • f) = c • T f
        rw [← Complex.re_add_im c, add_smul, mul_smul, hadd, add_smul, mul_smul]
        change T (c.re • f) + T (c.im • (Complex.I • f)) =
          c.re • T f + c.im • (Complex.I • T f)
        rw [hreal, hreal, hI] }
  exact L.mkContinuous ‖G‖ (jointHermitianExtension_bound G hG)

/-- The extension acts by applying the original map separately on the two fixed parts. -/
theorem jointHermitianExtension_apply {a b : ℝ} (G : E[a] →L[ℝ] E[b]) (hG) (f : E[a]) :
    jointHermitianExtension G hG f =
      G (jointHermitianReal f) + Complex.I • G (jointHermitianImag f) := by
  unfold jointHermitianExtension
  rfl

/-- The extension agrees with the initial map on the fixed subspace. -/
theorem jointHermitianExtension_apply_of_fixed {a b : ℝ} (G : E[a] →L[ℝ] E[b]) (hG)
    {f : E[a]} (hf : J[a] f = f) : jointHermitianExtension G hG f = G f := by
  rw [jointHermitianExtension_apply, jointHermitianReal, jointHermitianImag, hf,
    sub_self, smul_zero, smul_zero, map_zero, smul_zero, add_zero, ← two_smul ℝ f, smul_smul]
  norm_num

/-- The complex extension preserves the bound of the real map. -/
theorem norm_jointHermitianExtension_le {a b : ℝ} (G : E[a] →L[ℝ] E[b]) (hG) :
    ‖jointHermitianExtension G hG‖ ≤ ‖G‖ := by
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg G) fun f ↦ by
    rw [jointHermitianExtension_apply]
    exact jointHermitianExtension_bound G hG f

/-- Pointwise conjugate frequency reflection, leaving time fixed. -/
@[expose] def jointHermitianReflect (f : ST → ℂ) (z : ST) : ℂ :=
  conj (f (z.1, -z.2))

/-- The pointwise Hermitian real part before taking the weighted coordinate. -/
@[expose] def jointHermitianRealProfile (f : ST → ℂ) (z : ST) : ℂ :=
  (1 / 2 : ℝ) • (f z + jointHermitianReflect f z)

/-- The pointwise Hermitian imaginary part before taking the weighted coordinate. -/
@[expose] def jointHermitianImagProfile (f : ST → ℂ) (z : ST) : ℂ :=
  (-Complex.I) • ((1 / 2 : ℝ) • (f z - jointHermitianReflect f z))

/-- Both pointwise parts satisfy the Hermitian condition everywhere. -/
theorem jointHermitianParts_hermitian (a : ℝ) (f : ST → ℂ) :
    joint_hermitian_ae μ[a] (jointHermitianRealProfile f) ∧
    joint_hermitian_ae μ[a] (jointHermitianImagProfile f) := by
  constructor
  · exact ae_of_all _ fun z ↦ by
      simp only [jointHermitianRealProfile, jointHermitianReflect, neg_neg, Complex.real_smul,
        map_mul, map_add, Complex.conj_ofReal, Complex.conj_conj, Prod.mk.eta, add_comm]
  · exact ae_of_all _ fun z ↦ by
      simp only [jointHermitianImagProfile, jointHermitianReflect, neg_neg, Complex.real_smul,
        smul_eq_mul, map_mul, map_sub, map_neg, Complex.conj_I, Complex.conj_ofReal,
        Complex.conj_conj]
      ring

/-- The original decoded profile is recovered pointwise from its Hermitian parts. -/
theorem jointHermitianRealProfile_add_I_smul_jointHermitianImagProfile (f : ST → ℂ) :
    jointHermitianRealProfile f + Complex.I • jointHermitianImagProfile f = f := by
  funext z
  simp only [Pi.add_apply, Pi.smul_apply, jointHermitianRealProfile, jointHermitianImagProfile,
    smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, ← smul_add]
  rw [show f z + jointHermitianReflect f z + (f z - jointHermitianReflect f z) = f z + f z by abel,
    ← two_smul ℝ (f z), smul_smul]
  norm_num

/-- Multiplication by an even real weight commutes with the two Hermitian projections.
The weighted parts are represented by the projections of the original weighted coordinate. -/
theorem weighted_jointHermitianParts_ae {a : ℝ} {w : ST → ℝ} {f : ST → ℂ}
    (hw : ∀ z, w (z.1, -z.2) = w z)
    (hf : MemLp (fun z ↦ w z • f z) 2 μ[a]) :
    let u := hf.toLp (fun z ↦ w z • f z)
    ((jointHermitianReal u : E[a]) =ᵐ[μ[a]]
      fun z ↦ w z • jointHermitianRealProfile f z) ∧
    ((jointHermitianImag u : E[a]) =ᵐ[μ[a]]
      fun z ↦ w z • jointHermitianImagProfile f z) := by
  intro u
  have hJ : J[a] u =ᵐ[μ[a]] fun z ↦ w z • jointHermitianReflect f z := by
    filter_upwards [coeFn_jointConjReflection_ae u,
      (measurePreserving_joint_frequency_neg ν[a]).quasiMeasurePreserving.ae hf.coeFn_toLp]
      with z hz h
    rw [hz, h, hw, jointHermitianReflect]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  constructor
  · have he := (Lp.coeFn_smul (1 / 2 : ℝ) (u + J[a] u)).trans
      ((Lp.coeFn_add u (J[a] u)).const_smul (1 / 2 : ℝ))
    filter_upwards [he, hf.coeFn_toLp, hJ] with z hz hu hj
    rw [jointHermitianReal, hz, Pi.smul_apply, Pi.add_apply, hu, hj, ← smul_add,
      smul_comm (1 / 2 : ℝ) (w z), jointHermitianRealProfile]
  · have he := (Lp.coeFn_smul (-Complex.I) ((1 / 2 : ℝ) • (u - J[a] u))).trans
      (((Lp.coeFn_smul (1 / 2 : ℝ) (u - J[a] u)).trans
        ((Lp.coeFn_sub u (J[a] u)).const_smul (1 / 2 : ℝ))).const_smul (-Complex.I))
    filter_upwards [he, hf.coeFn_toLp, hJ] with z hz hu hj
    rw [jointHermitianImag, hz, Pi.smul_apply, Pi.smul_apply, Pi.sub_apply, hu, hj, ← smul_sub,
      smul_comm (1 / 2 : ℝ) (w z), smul_comm (-Complex.I) (w z), jointHermitianImagProfile]

/-- On the same tail, any even real multiplier gives square-integrable weighted
parts whose squared weighted norms add to the original squared weighted norm. -/
theorem weighted_jointHermitianParts_norm_sq {a : ℝ} {w : ST → ℝ} {f : ST → ℂ}
    (hw : ∀ z, w (z.1, -z.2) = w z)
    (hf : MemLp (fun z ↦ w z • f z) 2 μ[a]) :
    let g := fun z ↦ w z • jointHermitianRealProfile f z
    let k := fun z ↦ w z • jointHermitianImagProfile f z
    MemLp g 2 μ[a] ∧ MemLp k 2 μ[a] ∧
      lpNorm g 2 μ[a] ^ 2 + lpNorm k 2 μ[a] ^ 2 =
        lpNorm (fun z ↦ w z • f z) 2 μ[a] ^ 2 := by
  intro g k
  obtain ⟨hg, hk⟩ := weighted_jointHermitianParts_ae hw hf
  refine ⟨(Lp.memLp _).ae_eq hg, (Lp.memLp _).ae_eq hk, ?_⟩
  change lpNorm (fun z ↦ w z • jointHermitianRealProfile f z) 2 μ[a] ^ 2 +
    lpNorm (fun z ↦ w z • jointHermitianImagProfile f z) 2 μ[a] ^ 2 = _
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← eLpNorm_congr_ae hg, ← eLpNorm_congr_ae hk,
    ← Lp.norm_def, ← Lp.norm_def, ← toReal_eLpNorm, ← Lp.norm_toLp _ hf]
  exact jointHermitian_norm_sq (hf.toLp _)

/-- The full source norm splits exactly for the scheduled plus weight. -/
theorem weightedLevel_source_hermitian_split {A : ℕ → ℝ} {a γ h δ s : ℝ}
    (hS : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (t K : ℕ → ℝ)
    {f : ST → ℂ}
    (hf : MemLp (sourceX0Profile (sourceScheduleScale h δ)
      (weightedLevelFrequencyWeight hS t K γ h δ s) f) 2 μ[a]) :
    let H := sourceScheduleScale h δ
    let W := weightedLevelFrequencyWeight hS t K γ h δ s
    MemLp (sourceX0Profile H W (jointHermitianRealProfile f)) 2 μ[a] ∧
      MemLp (sourceX0Profile H W (jointHermitianImagProfile f)) 2 μ[a] ∧
      sourceX0 μ[a] H W (jointHermitianRealProfile f) ^ 2 +
        sourceX0 μ[a] H W (jointHermitianImagProfile f) ^ 2 =
        sourceX0 μ[a] H W f ^ 2 := by
  intro H W
  let w (z : ST) := sourceTimeWeight H z.1 * (W z * (japaneseBracket z.2)⁻¹)
  have he (F : ST → ℂ) : sourceX0Profile H W F = fun z ↦ w z • F z := by
    funext z
    exact (mul_smul _ _ _).symm
  have hw (z : ST) : w (z.1, -z.2) = w z := by
    simp only [w, W, weightedLevelFrequencyWeight_even, japaneseBracket_neg]
  simp only [sourceX0, he]
  exact weighted_jointHermitianParts_norm_sq hw (he f ▸ hf)

/-- Every scheduled temporal profile, including orders zero and one, has
the exact Hermitian norm decomposition on the same weighted tail. -/
theorem sourceTemporalWeightedProfile_hermitian_split {A : ℕ → ℝ} {a γ h δ s : ℝ}
    (hS : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (t K : ℕ → ℝ)
    (p : ℕ) {f : ST → ℂ}
    (hf : MemLp (sourceTemporalWeightedProfile hS t K γ h δ s p f) 2 μ[a]) :
    let W := sourceTemporalWeightedProfile hS t K γ h δ s p
    MemLp (W (jointHermitianRealProfile f)) 2 μ[a] ∧
      MemLp (W (jointHermitianImagProfile f)) 2 μ[a] ∧
      lpNorm (W (jointHermitianRealProfile f)) 2 μ[a] ^ 2 +
        lpNorm (W (jointHermitianImagProfile f)) 2 μ[a] ^ 2 =
        lpNorm (W f) 2 μ[a] ^ 2 := by
  exact weighted_jointHermitianParts_norm_sq (fun z ↦ by
    simp only [japaneseBracket_neg]) hf


/-- Each encoded source is recovered by encoding its reciprocal-weight decoding
on the same tail. Thus the decoded source domain covers the entire encoded space. -/
theorem weightedLevel_source_decode_toLp {a γ h δ s : ℝ} {A : ℕ → ℝ}
    (hS : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (t K : ℕ → ℝ)
    (hL : ∀ x > a, 0 < levelDelayLog h δ x) (f : E[a]) :
    let W := weightedLevelFrequencyWeight hS t K γ h δ s
    let F : ST → ℂ := fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) W z • f z
    let P := sourceX0Profile (sourceScheduleScale h δ) W F
    ∃ hP : MemLp P 2 μ[a], hP.toLp P = f := by
  intro W F P
  have hpos : ∀ᵐ z ∂μ[a], 0 < levelDelayLog h δ z.1 ∧ W z ≠ 0 := by
    filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
    exact ⟨hL z.1 hz, (weightedLevelFrequencyWeight_pos hS t K γ h δ s z).ne'⟩
  have he := (weightedFourier_source_decode_norm hpos f).1
  have hP : P =ᵐ[μ[a]] f := by
    refine EventuallyEq.trans (ae_of_all _ fun z ↦ ?_) he
    change sourceTimeWeight (sourceScheduleScale h δ) z.1 •
      (W z * (japaneseBracket z.2)⁻¹) • F z =
      (levelDelayLog h δ z.1 ^ (1 / 4 : ℝ) * W z * (japaneseBracket z.2)⁻¹) • F z
    rw [← mul_smul, mul_assoc, sourceTimeWeight, levelDelayLog]
  have hm := (Lp.memLp f).ae_eq hP.symm
  exact ⟨hm, Lp.ext (hm.coeFn_toLp.trans hP)⟩

/-- For arbitrary encoded source data, the complex extension yields a decoded
temporal field with the same contraction constant one. -/
theorem weighted_level_complex_temporal_input {a h δ Cb : ℝ} {A t K : ℕ → ℝ}
    (hS : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hL : ∀ x > a, 0 < levelDelayLog h δ x)
    (G : E[a] →L[ℝ] E[a]) (hG : ‖G‖ ≤ 1)
    (hfix : ∀ f, J[a] f = f → J[a] (G f) = G f) {F : ST → ℂ}
    (hF : MemLp (sourceX0Profile (sourceScheduleScale h δ)
      (weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb⁻¹) F) 2 μ[a]) :
    let H := sourceScheduleScale h δ
    let Wplus := weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb⁻¹
    let Wminus := weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb
    let f := hF.toLp (sourceX0Profile H Wplus F)
    let w : ST → ℂ := fun z ↦ (Wminus z)⁻¹ • jointHermitianExtension G hfix f z
    let W₀ := sourceTemporalWeightedProfile hS t K (100 * δ) h δ Cb 0 w
    (fun z ↦ weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • f z)
      =ᵐ[μ[a]] F ∧
      MemLp W₀ 2 μ[a] ∧
      lpNorm W₀ 2 μ[a] ≤ 1 * sourceX0 μ[a] H Wplus F := by
  let Gℂ := (jointHermitianExtension G hfix).restrictScalars ℝ
  have hbound : ‖Gℂ‖ ≤ 1 := by
    dsimp only [Gℂ]
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact (norm_jointHermitianExtension_le G hfix).trans hG
  exact weighted_level_temporal_input hS hL Gℂ hbound hF

private theorem decoded_add_I_ae {a : ℝ} (m : ST → ℝ) (u v : E[a]) :
    (fun z ↦ m z • (u + Complex.I • v) z) =ᵐ[μ[a]]
      fun z ↦ m z • u z + Complex.I • (m z • v z) := by
  filter_upwards [Lp.coeFn_add u (Complex.I • v), Lp.coeFn_smul Complex.I v] with z hz hi
  rw [hz, Pi.add_apply, hi, Pi.smul_apply, smul_add, smul_comm (m z) Complex.I]

private theorem integral_pair_split {a : ℝ} {f u v k : ST → ℂ}
    (he : f =ᵐ[μ[a]] fun z ↦ u z + Complex.I • v z)
    (hu : Integrable (fun z ↦ u z * k z) μ[a])
    (hv : Integrable (fun z ↦ v z * k z) μ[a]) :
    (∫ z, f z * k z ∂μ[a]) =
      (∫ z, u z * k z ∂μ[a]) +
        Complex.I * (∫ z, v z * k z ∂μ[a]) := by
  calc
    _ = ∫ z, u z * k z + Complex.I * (v z * k z) ∂μ[a] := by
      apply integral_congr_ae
      filter_upwards [he] with z hz
      rw [hz, add_mul, smul_eq_mul, mul_assoc]
    _ = _ := by rw [integral_add hu (hv.const_mul Complex.I), integral_const_mul]

private theorem integrable_weighted_test_pair {a : ℝ} {u p : ST → ℂ}
    (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
    (hu : MemLp u 2 μ[a]) (j : ℤ) (hj : j ≤ 4) :
    Integrable (fun z ↦ u z *
      conj ((japaneseBracket z.2 ^ j) • 𝓕 (fun x ↦ p (z.1, x)) z.2))
      μ[a] := by
  have hm : backwardSourceMeasure a = μ[a] := by
    rw [backwardSourceMeasure, Measure.volume_eq_prod,
      Measure.restrict_prod_eq_prod_univ]
  have htest := memLp_weighted_spatial_fourier_wave hp hpc a
    (w := fun _ ↦ (1 : ℝ)) measurable_const continuousOn_const (j := j) hj
  rw [hm] at htest
  have ht : MemLp (fun z : ST ↦ (japaneseBracket z.2 ^ j) •
      𝓕 (fun x ↦ p (z.1, x)) z.2) 2 μ[a] := by
    simpa only [one_mul] using htest
  have hconj : MemLp (fun z : ST ↦ conj ((japaneseBracket z.2 ^ j) •
      𝓕 (fun x ↦ p (z.1, x)) z.2)) 2 μ[a] := by
    apply (Complex.conjCLE.toContinuousLinearMap.comp_memLp' ht).ae_eq
    exact ae_of_all _ fun z ↦ Complex.conjCLE_apply _
  exact hu.integrable_mul hconj

local notation "S" => 𝓢(Space, ℂ)
local notation "chart[" f "]" => jointSpatialSlice (temporalHnegTwoProfile f)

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


/-- The exact localized second temporal identity holds for arbitrary source data
after complexifying the inverse on its Hermitian subspace. The pairing premise
is the real compact-test equality of the weighted level inverse. -/
theorem weighted_level_complex_temporal_weak_second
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
      (weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb⁻¹) FF) 2 μ[a])
    :
    let H := sourceScheduleScale h δ
    let V := fun z : ST ↦ W₀ z + (H z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1
    let Wplus := weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb⁻¹
    let Wminus := weightedLevelFrequencyWeight hS t K (100 * δ) h δ Cb
    let f := hF.toLp (sourceX0Profile H Wplus FF)
    let Gℂ := jointHermitianExtension G (fun u hu ↦ (hComm u).symm.trans (congrArg G hu))
    let wF : ST → ℂ := fun z ↦ (Wminus z)⁻¹ • Gℂ f z
    let adjoint := weightedLevelWaveAdjoint (Set.prod (Ioi a) Ω) (V := V) hB hc hd
    (∀ (p : weightedLevelCompactTests (Set.prod (Ioi a) Ω)) (u : E[a]),
      let lhs := fun z ↦ ((Wminus z)⁻¹ • G u z) * conj (weightedLevelTestFourier (adjoint p) z)
      let rhs := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus z • u z) *
        conj (weightedLevelTestFourier (p : ST → ℝ) z)
      Integrable lhs μ[a] ∧ Integrable rhs μ[a] ∧
        (∫ z, (lhs z).re ∂μ[a]) = ∫ z, (rhs z).re ∂μ[a]) →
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
  intro H V Wplus Wminus f Gℂ wF adjoint hPair
  have hγ : 0 ≤ 100 * δ := mul_nonneg (by norm_num) hδ.le
  let ms := weightedFourierSourceReciprocal (levelDelayLog h δ) Wplus
  let mw := fun z : ST ↦ (Wminus z)⁻¹
  let F (u : E[a]) : ST → ℂ := fun z ↦ ms z • u z
  let W (u : E[a]) : ST → ℂ := fun z ↦ mw z • u z
  have hfRep : F f =ᵐ[μ[a]] FF := by
    have hpos : ∀ᵐ z ∂μ[a], ms z ≠ 0 := by
      filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
      dsimp only [ms]
      rw [weightedFourierSourceReciprocal_eq_inv Wplus z (zero_le_one.trans (hL _ hz))]
      exact inv_ne_zero (mul_ne_zero (mul_ne_zero
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hL _ hz)) _).ne'
        (weightedLevelFrequencyWeight_pos hS t K (100 * δ) h δ Cb⁻¹ z).ne')
        (inv_ne_zero (japaneseBracket_pos _).ne'))
    apply weightedFourier_decode_of_encode_ae hpos
    filter_upwards [hF.coeFn_toLp, ae_time_gt_on_late_product volume volume a] with z hz ht'
    dsimp only [ms]
    rw [hz, weightedFourierSourceReciprocal_eq_inv Wplus z (zero_le_one.trans (hL _ ht')),
      inv_inv, sourceX0Profile, ← mul_smul, sourceTimeWeight, levelDelayLog, mul_assoc]
  have hwLp (u : E[a]) : MemLp (W u) 2 μ[a] :=
    (memLp_sourceMinusWeight_decode (K := K) (C := Cb) (h := h) ht hA hS hγ hδ.le ha u).1
  have hFLp (u : E[a]) : MemLp (sourceHnegOneProfile (F u)) 2 μ[a] := by
    have heq : sourceX0Decode H Wplus (⇑u) =ᵐ[μ[a]] F u := by
      filter_upwards [ae_time_gt_on_late_product volume volume a] with z hz
      change _ = ms z • u z
      dsimp only [ms]
      rw [weightedFourierSourceReciprocal_eq_inv Wplus z (zero_le_one.trans (hL _ hz))]
      change (sourceTimeWeight H z.1 * (Wplus z * (japaneseBracket z.2)⁻¹))⁻¹ • u z =
        (sourceTimeWeight H z.1 * Wplus z * (japaneseBracket z.2)⁻¹)⁻¹ • u z
      rw [mul_assoc]
    exact (memLp_sourceHnegOneProfile_sourceX0Decode (K := K) (C := Cb)
      ht hA hS hγ hδ.le ha hL u).1.ae_eq
        (heq.mono fun z hz ↦ congrArg ((japaneseBracket z.2)⁻¹ • ·) hz)
  have hFFLp : MemLp (sourceHnegOneProfile FF) 2 μ[a] :=
    (hFLp f).ae_eq (hfRep.mono fun z hz ↦ congrArg ((japaneseBracket z.2)⁻¹ • ·) hz)
  have hfull (p : ST → ℂ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p)
      (hps : tsupport p ⊆ Ioi a ×ˢ Ω) :
      let op := fun z ↦ backwardTestWave B c d p z + V z • p z
      let k := fun z : ST ↦ conj (𝓕 (fun x ↦ op (z.1, x)) z.2)
      let l := fun z : ST ↦ conj (𝓕 (fun x ↦ p (z.1, x)) z.2)
      (∫ z, wF z * k z ∂μ[a]) =
        ∫ z, FF z * l z ∂μ[a] := by
    intro op k l
    have hop : ContDiff ℝ ∞ op := (contDiff_backwardTestWave hB hc hd hp).add (hV.smul hp)
    have hopc : HasCompactSupport op :=
      (hasCompactSupport_backwardTestWave B c d hpc).add (hpc.smul_left (f := V))
    have hlhs (u : E[a]) : Integrable (fun z ↦ W u z * k z) μ[a] := by
      simpa only [zpow_zero, one_smul] using integrable_weighted_test_pair hop hopc (hwLp u) 0 (by norm_num)
    have hrhs (u : E[a]) : Integrable (fun z ↦ F u z * l z) μ[a] := by
      apply (integrable_weighted_test_pair hp hpc (hFLp u) 1 (by norm_num)).congr
      exact ae_of_all _ fun z ↦ by
        simp only [sourceHnegOneProfile, zpow_one, Complex.real_smul, Complex.ofReal_inv,
          map_mul, Complex.conj_ofReal]
        rw [mul_mul_mul_comm, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (japaneseBracket_pos _).ne'), one_mul]
    have hpart (u : E[a]) (hu : J[a] u = u) :
        (∫ z, W (G u) z * k z ∂μ[a]) =
          ∫ z, F u z * l z ∂μ[a] := by
      have hsym := (jointConjReflection_eq_self_iff u).mp hu
      have hsymG := (jointConjReflection_eq_self_iff (G u)).mp
        ((hComm u).symm.trans (congrArg G hu))
      have hWe := ae_of_all μ[a] fun z ↦ congrArg Inv.inv
        (weightedLevelFrequencyWeight_even hS t K (100 * δ) h δ Cb z)
      have hFe : ∀ᵐ z ∂μ[a], ms (z.1, -z.2) = ms z :=
        weightedFourierSourceReciprocal_even (levelDelayLog h δ)
          (ae_of_all _ (weightedLevelFrequencyWeight_even hS t K (100 * δ) h δ Cb⁻¹))
      exact weighted_level_complex_adjoint_pairing hB hc hd hV adjoint
        (weightedLevelWaveAdjoint_apply hB hc hd) (hsymG.smul_even hWe) (hsym.smul_even hFe)
        (fun q ↦ hPair q u) hp hpc hps
    have hWsplit : wF =ᵐ[μ[a]] fun z ↦
        W (G (jointHermitianReal f)) z + Complex.I • W (G (jointHermitianImag f)) z := by
      simpa only [wF, Gℂ, jointHermitianExtension_apply] using
        decoded_add_I_ae mw (G (jointHermitianReal f)) (G (jointHermitianImag f))
    have hFsplit : FF =ᵐ[μ[a]] fun z ↦
        F (jointHermitianReal f) z + Complex.I • F (jointHermitianImag f) z := by
      refine hfRep.symm.trans ?_
      simpa only [jointHermitianReal_add_I_smul_jointHermitianImag] using
        decoded_add_I_ae ms (jointHermitianReal f) (jointHermitianImag f)
    rw [integral_pair_split hWsplit (hlhs _) (hlhs _), integral_pair_split hFsplit (hrhs _) (hrhs _),
      hpart _ (jointConjReflection_jointHermitianReal f),
      hpart _ (jointConjReflection_jointHermitianImag f)]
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
  have hw := memLp_jointSpatialSlice (hwLp (Gℂ f))
  have hF₀ := memLp_jointSpatialSlice hFFLp
  have hFF₀ : ∀ᵐ x ∂ν[a], ⇑(jointSpatialSlice (sourceHnegOneProfile FF) x) =ᵐ[volume]
      fun ξ ↦ ((japaneseBracket ξ ^ (-1 : ℤ) : ℝ) : ℂ) * FF (x, ξ) := by
    simpa only [sourceHnegOneProfile, zpow_neg, zpow_one, Complex.real_smul] using hF₀.2.1
  exact temporal_physical_weak_second v m χ₁ hχ₁ H V₀ hWconst hVprofile hU hB hc hd
    hmatch hmatchDeriv hhalf hhalfDeriv hmetric hW
    (hc₁ := hc₁) (hp₁ := hp₁) (hcd := hcd) (hpd := hpd) (hc₂ := hc₂) (hp₂ := hp₂)
    (hw.1.locallyIntegrable (by norm_num)) (hF₀.1.locallyIntegrable (by norm_num))
    hw.2.1 hFF₀ (fun p hp hpc hps ↦
      (weighted_level_physical_weak_equation hB hc hd hV hpot (hwLp (Gℂ f)) hFFLp hfull p hp hpc hps).2.2.2)

end NLW
