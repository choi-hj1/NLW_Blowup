module

public import NLW.Scalar.BackwardTestSystem
public import NLW.Scalar.BackwardWaveRange
public import NLW.Scalar.BackwardCoefficientRealization

import all NLW.Scalar.BackwardAdjointBridge
import all NLW.Scalar.BackwardProductTests
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

/-! # Physical realization of the Bessel-coordinate test wave

The time derivatives of the displacement and drift are taken before the
spatial slice is embedded in tempered distributions. Mixed derivatives
commute for the smooth spacetime test.
-/

public section

open MeasureTheory FourierTransform LineDeriv
open scoped ContDiff ENNReal FourierTransform SchwartzMap LineDeriv

namespace NLW

local notation "ST" => ℝ × Space
local notation "τ" => ((1, 0) : ST)
local notation "S" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "ι" => SchwartzMap.toTemperedDistributionCLM Space ℂ (volume : Measure Space)
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem transport_split {B : ST → Space} {c : ST → ℝ} {f : ST → ℂ} {q : ST}
    (hf : DifferentiableAt ℝ f q) :
    backwardShiftedTransport B c f q =
      fderiv ℝ f q τ + backwardSpatialTransport B c (fun x ↦ f (q.1, x)) q := by
  rw [backwardShiftedTransport, backwardSpatialTransport, fderiv_eval_space hf,
    show ((1 : ℝ), B q) = τ + (0, B q) by simp, map_add, add_assoc]

private theorem fderiv_fixed_direction {F : ST → ℂ} (hF : ContDiff ℝ ∞ F) (q a b : ST) :
    fderiv ℝ (fun p ↦ fderiv ℝ F p a) q b = fderiv ℝ (fderiv ℝ F) q b a := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) q :=
    ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q
  exact congrArg (fun D : ST →L[ℝ] ℂ ↦ D b)
    (((ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp q hd.hasFDerivAt).fderiv)

private theorem spatial_transport_time {B : ST → Space} {c : ST → ℝ} {z : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hz : ContDiff ℝ ∞ z) (q : ST) :
    fderiv ℝ (fun p ↦ backwardSpatialTransport B c (fun x ↦ z (p.1, x)) p) q τ =
      backwardSpatialTransport B c (fun x ↦ fderiv ℝ z (q.1, x) τ) q +
      backwardSpatialTransport (fun p ↦ fderiv ℝ B p τ) (fun p ↦ fderiv ℝ c p τ)
        (fun x ↦ z (q.1, x)) q := by
  have hzd := hz.differentiable (by simp)
  have hzt : Differentiable ℝ (fun p ↦ fderiv ℝ z p τ) :=
    ((hz.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp)
  let I := ContinuousLinearMap.inr ℝ ℝ Space
  have hD :
      (fun p ↦ backwardSpatialTransport B c (fun x ↦ z (p.1, x)) p) =
        fun p ↦ fderiv ℝ z p (I (B p)) + c p • z p := by
    funext p
    rw [backwardSpatialTransport, fderiv_eval_space (hzd p)]
    rfl
  have hB' : HasFDerivAt (fun p ↦ I (B p)) (I.comp (fderiv ℝ B q)) q :=
    I.hasFDerivAt.comp q ((hB.differentiable (by simp) q).hasFDerivAt)
  have hL : DifferentiableAt ℝ (fderiv ℝ z) q :=
    ((hz.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) q
  have hsym := (hz.contDiffAt (x := q)).isSymmSndFDerivAt (by simp)
  rw [hD, show (fun p ↦ fderiv ℝ z p (I (B p)) + c p • z p) =
      (fun p ↦ fderiv ℝ z p (I (B p))) + c • z from rfl,
    fderiv_add (hL.clm_apply hB'.differentiableAt)
      ((hc.differentiable (by simp) q).smul (hzd q)),
    fderiv_clm_apply hL hB'.differentiableAt, hB'.fderiv,
    fderiv_smul (hc.differentiable (by simp) q) (hzd q)]
  simp only [FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    backwardSpatialTransport, fderiv_eval_space (hzd q), fderiv_eval_space (hzt q),
    fderiv_fixed_direction hz]
  change fderiv ℝ z q (0, fderiv ℝ B q τ) +
      fderiv ℝ (fderiv ℝ z) q τ (0, B q) + _ = _
  rw [hsym.eq τ (0, B q)]
  abel

/-- On a smooth spacetime function, the wave slice expands into the second time
derivative, twice the spatial transport of the first time derivative, the time
derivative of the transport, and the squared transport and divergence terms. -/
theorem backwardTestWave_slice_expansion {B : ST → Space} {c : ST → ℝ}
    {d : Fin 3 → Fin 3 → ST → ℝ} {z : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
    (hz : ContDiff ℝ ∞ z) (q : ST) :
    backwardTestWave B c d z q =
      fderiv ℝ (fun p ↦ fderiv ℝ z p τ) q τ +
      (2 : ℝ) • backwardSpatialTransport B c (fun x ↦ fderiv ℝ z (q.1, x) τ) q +
      backwardSpatialTransport (fun p ↦ fderiv ℝ B p τ) (fun p ↦ fderiv ℝ c p τ)
        (fun x ↦ z (q.1, x)) q +
      backwardSpatialTransport B c
        (fun x ↦ backwardSpatialTransport B c (fun y ↦ z (q.1, y)) (q.1, x)) q +
      backwardSpatialDivergence d (fun x ↦ z (q.1, x)) q := by
  let zt : ST → ℂ := fun p ↦ fderiv ℝ z p τ
  let P : ST → ℂ := fun p ↦ backwardSpatialTransport B c (fun x ↦ z (p.1, x)) p
  have hzt : ContDiff ℝ ∞ zt := (hz.fderiv_right (by simp)).clm_apply contDiff_const
  have hzd := hz.differentiable (by simp)
  have hP : ContDiff ℝ ∞ P := by
    have heq : P = fun p ↦ fderiv ℝ z p (0, B p) + c p • z p := by
      funext p
      dsimp only [P]
      rw [backwardSpatialTransport, fderiv_eval_space (hzd p)]
    rw [heq]
    exact ((hz.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_const.prodMk hB)).add
      (hc.smul hz)
  have hT : backwardShiftedTransport B c z = zt + P := funext fun p ↦ transport_split (hzd p)
  have hflux (i : Fin 3) : Differentiable ℝ (fun p : ST ↦ ∑ k : Fin 3,
      d i k p • fderiv ℝ z p (0, EuclideanSpace.single k 1)) :=
    (ContDiff.sum (n := ∞) fun k _ ↦ (hd i k).smul
      ((hz.fderiv_right (by simp)).clm_apply contDiff_const)).differentiable (by simp)
  have hM :
      (∑ i : Fin 3, fderiv ℝ (fun p : ST ↦ ∑ k : Fin 3,
        d i k p • fderiv ℝ z p (0, EuclideanSpace.single k 1)) q (0, EuclideanSpace.single i 1)) =
      -(backwardSpatialDivergence d (fun x ↦ z (q.1, x)) q) := by
    rw [backwardSpatialDivergence, neg_neg]
    apply Finset.sum_congr rfl
    intro i _
    rw [← fderiv_eval_space (hflux i q)]
    congr 2
    funext x
    exact Finset.sum_congr rfl fun k _ ↦ by rw [fderiv_eval_space (hzd (q.1, x))]
  have hs1 : DifferentiableAt ℝ (fun x ↦ zt (q.1, x)) q.2 :=
    (hzt.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  have hs2 : DifferentiableAt ℝ (fun x ↦ P (q.1, x)) q.2 :=
    (hP.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
  rw [backwardTestWave, transport_split ((contDiff_backwardShiftedTransport hB hc hz).differentiable (by simp) q),
    hT, fderiv_add (hzt.differentiable (by simp) q) (hP.differentiable (by simp) q),
    hM, sub_neg_eq_add]
  change fderiv ℝ zt q τ + fderiv ℝ P q τ +
      backwardSpatialTransport B c ((fun x ↦ zt (q.1, x)) + (fun x ↦ P (q.1, x))) q + _ = _
  rw [spatial_transport_time hB hc hz]
  simp only [backwardSpatialTransport, fderiv_add hs1 hs2, FunLike.coe_add,
    Pi.add_apply, smul_add, two_smul]
  simp only [zt, P, backwardSpatialTransport, smul_add]
  abel

private theorem embed_coefficient (c : ℂ) (a χ : S) :
    TemperedDistribution.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a) (ι χ) =
      ι (SchwartzMap.smulLeftCLM ℂ (backwardBesselPhysicalCoefficient c a) χ) := by
  ext1 ψ
  simp only [TemperedDistribution.smulLeftCLM_apply_apply,
    SchwartzMap.toTemperedDistributionCLM_apply_apply]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (backwardBesselPhysicalCoefficient_temperate c a),
      SchwartzMap.smulLeftCLM_apply_apply (backwardBesselPhysicalCoefficient_temperate c a)]
    simp only [smul_eq_mul]
    ring

private theorem reconstruct_add (r : ℝ) (u v : L²) :
    backwardBesselReconstruct r (u + v) =
      backwardBesselReconstruct r u + backwardBesselReconstruct r v := by
  have h (x : L²) : backwardBesselReconstruct r x =
      TemperedDistribution.besselPotential Space ℂ (-r) (𝓕⁻ (x : 𝓢'(Space, ℂ))) := by
    symm
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff r _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  simp only [h, ← Lp.toTemperedDistributionCLM_apply, map_add, fourierInv_add]

private theorem reconstruct_smul (r : ℝ) (c : ℂ) (u : L²) :
    backwardBesselReconstruct r (c • u) = c • backwardBesselReconstruct r u := by
  have h (x : L²) : backwardBesselReconstruct r x =
      TemperedDistribution.besselPotential Space ℂ (-r) (𝓕⁻ (x : 𝓢'(Space, ℂ))) := by
    symm
    apply (TemperedDistribution.besselPotential_neg_apply_eq_iff r _ _).2
    rw [besselPotential_backwardBesselReconstruct, Lp.fourierInv_toTemperedDistribution_eq]
  simp only [h, ← Lp.toTemperedDistributionCLM_apply, map_smul, fourierInv_smul]

private theorem reconstruct_lower (s : ℤ) (u : L²) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselLower 1 u) =
      backwardBesselReconstruct (s : ℝ) u := by
  simpa only [Int.cast_sub, Int.cast_one, Nat.cast_one] using
    backwardBesselReconstruct_lower (s : ℝ) 1 u

private theorem reconstruct_drift_embed (s : ℤ) (c : Fin 3 → ℂ) (a : Fin 3 → S)
    (u : L²) (χ : S) (h : backwardBesselReconstruct (s : ℝ) u = ι χ) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDrift s c a u) =
      ι (backwardBesselTestDrift c a χ) := by
  simp only [backwardBesselReconstruct_drift, h, backwardBesselTestDrift,
    FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add,
    Pi.add_apply, ContinuousLinearMap.comp_apply, lineDerivOpCLM_apply,
    TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq, embed_coefficient, map_add,
    map_sum, map_smul]

private theorem reconstruct_divergence_embed (s : ℤ) (c : Fin 3 → Fin 3 → ℂ)
    (a : Fin 3 → Fin 3 → S) (u : L²) (χ : S) (h : backwardBesselReconstruct (s : ℝ) u = ι χ) :
    backwardBesselReconstruct ((s - 2 : ℤ) : ℝ) (backwardBesselDivergence s c a u) =
      ι (backwardBesselTestDivergence c a χ) := by
  simp only [backwardBesselReconstruct_divergence, h, backwardBesselTestDivergence, FunLike.coe_neg,
    Pi.neg_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply, lineDerivOpCLM_apply,
    TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq, embed_coefficient, map_neg, map_sum]

private theorem reconstruct_shift_embed (s : ℤ) (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (u : L²) (χ : S) (t : ℝ) (h : backwardBesselReconstruct (s : ℝ) u = ι χ) :
    backwardBesselReconstruct ((s - 1 : ℤ) : ℝ) (backwardBesselDriftShift s (-b) β t u) =
      ι (backwardBesselTestDriftShift b β t χ) := by
  change backwardBesselReconstruct ((s - 1 : ℤ) : ℝ)
      (backwardBesselDrift s (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) u +
        ((-b : ℝ) : ℂ) • backwardBesselLower 1 u) =
    ι (backwardBesselTestDrift (fun i ↦ (β i).constant t) (fun i ↦ (β i).profile t) χ - (b : ℂ) • χ)
  rw [reconstruct_add, reconstruct_smul, reconstruct_lower, h,
    reconstruct_drift_embed _ _ _ _ _ h, map_sub, map_smul, Complex.ofReal_neg, sub_eq_add_neg]
  exact congrArg (fun v ↦ ι (backwardBesselTestDrift (fun i ↦ (β i).constant t)
    (fun i ↦ (β i).profile t) χ) + v) (neg_smul (b : ℂ) (ι χ))

/-- The source constructed in the order-`j-1` chart reconstructs to the actual
wave slice. The three input reconstructions are the displacement and its first
and second time derivatives on that slice. The physical coefficient identities
match the constant-plus-Schwartz realizations. -/
theorem backwardBesselReconstruct_backwardTestSource
    {B : ST → Space} {c : ST → ℝ} {d : Fin 3 → Fin 3 → ST → ℝ} {z : ST → ℂ}
    (hB : ContDiff ℝ ∞ B) (hc : ContDiff ℝ ∞ c) (hd : ∀ i k, ContDiff ℝ ∞ (d i k))
    (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z)
    (j : ℤ) (b t : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    (hmatch : ∀ i x,
      backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ i x,
      backwardBesselPhysicalCoefficient ((β i).constantDeriv t) ((β i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) τ) i : ℂ))
    (hhalf : ∀ x, c (t, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (t, y) i) x e[i]) / 2 - b)
    (hhalfDeriv : ∀ x, fderiv ℝ c (t, x) τ =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (t, y) τ) i) x e[i]) / 2)
    (hmetric : ∀ i k x, backwardBesselPhysicalCoefficient ((g i k).constant t) ((g i k).profile t) x =
      (d i k (t, x) : ℂ))
    (Z Zt : ℝ → L²) (Ztt : L²) (χ χt χtt : S)
    (hχ : ∀ x, χ x = z (t, x))
    (hχt : ∀ x, χt x = fderiv ℝ z (t, x) τ)
    (hχtt : ∀ x, χtt x = fderiv ℝ (fun p ↦ fderiv ℝ z p τ) (t, x) τ)
    (hZ : backwardBesselReconstruct ((j + 1 : ℤ) : ℝ) (Z t) = ι χ)
    (hZt : backwardBesselReconstruct (j : ℝ) (Zt t) = ι χt)
    (hZtt : backwardBesselReconstruct ((j - 1 : ℤ) : ℝ) Ztt = ι χtt) :
    backwardBesselReconstruct ((j - 1 : ℤ) : ℝ) (backwardTestSource j b β g Z Zt Ztt t) =
      ι (backwardWaveTestOperator hB hc hd z t) := by
  let Q := backwardBesselTestDriftShift b β t
  let Qt := backwardBesselTestDrift (fun i ↦ (β i).constantDeriv t) (fun i ↦ (β i).profileDeriv t)
  let M := backwardBesselTestDivergence (fun i k ↦ (g i k).constant t) (fun i k ↦ (g i k).profile t)
  have hQZ :
      backwardBesselReconstruct (j : ℝ) (backwardBesselDriftShift (j + 1) (-b) β t (Z t)) =
        ι (Q χ) := by
    simpa only [add_sub_cancel_right, Q] using reconstruct_shift_embed (j + 1) b β _ _ t hZ
  have hQt :
      backwardBesselReconstruct (j : ℝ) (backwardBesselDrift (j + 1)
        (fun i ↦ (β i).constantDeriv t) (fun i ↦ (β i).profileDeriv t) (Z t)) = ι (Qt χ) := by
    simpa only [Qt, add_sub_cancel_right] using reconstruct_drift_embed (j + 1)
      (fun i ↦ (β i).constantDeriv t) (fun i ↦ (β i).profileDeriv t) _ _ hZ
  have hM :
      backwardBesselReconstruct ((j - 1 : ℤ) : ℝ)
        (backwardBesselDivergence (j + 1) (fun i k ↦ (g i k).constant t)
          (fun i k ↦ (g i k).profile t) (Z t)) = ι (M χ) := by
    simpa only [M, show j + 1 - 2 = j - 1 by omega] using
      reconstruct_divergence_embed (j + 1) (fun i k ↦ (g i k).constant t)
        (fun i k ↦ (g i k).profile t) _ _ hZ
  simp only [backwardTestSource, reconstruct_add, reconstruct_smul, hZtt, reconstruct_lower,
    hQt, hM, reconstruct_shift_embed j b β _ _ t hZt, reconstruct_shift_embed j b β _ _ t hQZ]
  simp only [← map_smul, ← map_add]
  apply congrArg (fun f : S ↦ ι f)
  ext x
  have hbs : Differentiable ℝ (fun x : Space ↦ B (t, x)) :=
    (hB.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hbt : Differentiable ℝ (fun x : Space ↦ fderiv ℝ B (t, x) τ) :=
    (((hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hS (ψ : S) (x : Space) : Q ψ x = backwardSpatialTransport B c ψ (t, x) :=
    backwardBesselTestDriftShift_pointwise β b t hbs hmatch hhalf ψ x
  have hST : Qt χ x = backwardSpatialTransport (fun p ↦ fderiv ℝ B p τ)
      (fun p ↦ fderiv ℝ c p τ) χ (t, x) := by
    change backwardBesselTestDrift (fun i ↦ (β i).constantDeriv t)
      (fun i ↦ (β i).profileDeriv t) χ x = _
    rw [backwardBesselTestDrift_pointwise hbt hmatchDeriv, backwardSpatialTransport, hhalfDeriv]
  have hMS : M χ x = backwardSpatialDivergence d χ (t, x) :=
    backwardBesselTestDivergence_pointwise t hmetric χ x
  change (χtt + Q ((2 : ℂ) • χt) + Qt χ + Q (Q χ) + M χ) x = _
  rw [map_smul, backwardWaveTestOperator_apply hB hc hd hz hzc,
    backwardTestWave_slice_expansion hB hc hd hz]
  simp only [add_apply, smul_apply, hχtt, hS, hST, hMS]
  rw [show (Q χ : Space → ℂ) = (fun y ↦ backwardSpatialTransport B c χ (t, y)) from funext (hS χ),
    show (χ : Space → ℂ) = (fun y ↦ z (t, y)) from funext hχ,
    show (χt : Space → ℂ) = (fun y ↦ fderiv ℝ z (t, y) τ) from funext hχt,
    Complex.real_smul, Complex.ofReal_ofNat]
  rfl

end NLW
