module

public import NLW.Scalar.BackwardAdjointBridge
public import NLW.Scalar.BackwardBesselUniqueness
public import NLW.Scalar.BackwardCoefficientRealization

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Orthogonal uniqueness for the encoded backward wave -/

public section

noncomputable section

open Filter Set MeasureTheory FourierTransform
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "e[" i "]" => EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem fderiv_spatial_coordinate {B : ST → Space} (hB : Differentiable ℝ B)
    (s : ℝ) (x w : Space) (i : Fin 3) :
    fderiv ℝ (fun y ↦ B (s, y) i) x w = (fderiv ℝ B (s, x) (0, w)) i := by
  have hp : HasFDerivAt (fun y : Space ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ Space) x :=
    (hasFDerivAt_const s x).prodMk (hasFDerivAt_id x)
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
    ((hB (s, x)).hasFDerivAt.comp x hp)).fderiv
  exact congrArg (fun f : Space →L[ℝ] ℝ ↦ f w) h

private theorem fderiv_drift_coordinate {B : ST → Space} (hB : Differentiable ℝ B)
    (p v : ST) (i : Fin 3) :
    fderiv ℝ (fun q ↦ B q i) p v = (fderiv ℝ B p v) i := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
    (hB p).hasFDerivAt).fderiv
  exact congrArg (fun f : ST →L[ℝ] ℝ ↦ f v) h

private theorem fderiv_const_direction {B : ST → Space} (hB : Differentiable ℝ (fderiv ℝ B))
    (p v w : ST) :
    fderiv ℝ (fun q ↦ fderiv ℝ B q w) p v = fderiv ℝ (fderiv ℝ B) p v w := by
  let A := ContinuousLinearMap.apply ℝ Space w
  have h := (A.hasFDerivAt.comp p (hB p).hasFDerivAt).fderiv
  exact congrArg (fun f : ST →L[ℝ] Space ↦ f v) h

private theorem backwardHalfDivergenceShift_eq_spatial {B : ST → Space}
    (hB : ContDiff ℝ ∞ B) (s b : ℝ) (x : Space) :
    backwardHalfDivergenceShift B b (s, x) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ B (s, y) i) x e[i]) / 2 - b := by
  simp only [fderiv_spatial_coordinate (hB.differentiable (by simp)),
    EuclideanSpace.basisFun_apply, backwardHalfDivergenceShift]

/-- The time derivative of the shifted half divergence is half the spatial divergence
of the time derivative of the drift. The constant shift drops out. -/
theorem fderiv_backwardHalfDivergenceShift_time {B : ST → Space}
    (hB : ContDiff ℝ ∞ B) (s b : ℝ) (x : Space) :
    fderiv ℝ (backwardHalfDivergenceShift B b) (s, x) (1, 0) =
      (∑ i : Fin 3, fderiv ℝ (fun y ↦ (fderiv ℝ B (s, y) (1, 0)) i) x e[i]) / 2 := by
  let F (v : ST) (p : ST) := fderiv ℝ B p v
  have hD : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
  have hF (v : ST) : ContDiff ℝ ∞ (F v) := hD.clm_apply contDiff_const
  let g (i : Fin 3) (p : ST) : ℝ := (F (0, e[i]) p) i
  have hg (i : Fin 3) : ContDiff ℝ ∞ (g i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hF (0, e[i]))
  have hs : ContDiff ℝ ∞ (∑ i : Fin 3, g i) := by
    change ContDiff ℝ ∞ (fun p ↦ (∑ i : Fin 3, g i) p)
    simp only [Finset.sum_apply]
    exact ContDiff.sum fun i _ ↦ hg i
  have hsum : backwardHalfDivergenceShift B b =
      (fun p ↦ (∑ i : Fin 3, g i) p * (2 : ℝ)⁻¹ - b) := by
    funext p
    simp only [backwardHalfDivergenceShift, Finset.sum_apply, g, F, EuclideanSpace.basisFun_apply,
      div_eq_mul_inv]
  rw [hsum, fderiv_sub_const, fderiv_mul_const (hs.differentiable (by simp) _),
    fderiv_sum (fun i _ ↦ (hg i).differentiable (by simp) _)]
  simp only [smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_spatial_coordinate ((hF (1, 0)).differentiable (by simp))]
  have hg' : fderiv ℝ (g i) (s, x) (1, 0) =
      (fderiv ℝ (F (0, e[i])) (s, x) (1, 0)) i :=
    fderiv_drift_coordinate ((hF (0, e[i])).differentiable (by simp)) _ _ _
  rw [hg', fderiv_const_direction (hD.differentiable (by simp))]
  change (fderiv ℝ (fderiv ℝ B) (s, x) (1, 0) (0, e[i])) i =
    (fderiv ℝ (fun p ↦ fderiv ℝ B p (1, 0)) (s, x) (0, e[i])) i
  rw [fderiv_const_direction (hD.differentiable (by simp))]
  exact congrArg (fun y : Space ↦ y i)
    (hB.contDiffAt.isSymmSndFDerivAt (by simp) (1, 0) (0, e[i]))

private theorem backwardBesselReconstruct_zero_field (s : ℝ) :
    backwardBesselReconstruct s (0 : L²) = 0 := by
  have h := besselPotential_backwardBesselReconstruct s (0 : L²)
  rw [FourierTransform.fourierInv_zero, ← Lp.toTemperedDistributionCLM_apply, map_zero] at h
  have h' := congrArg (TemperedDistribution.besselPotential Space ℂ (-s)) h
  simpa only [TemperedDistribution.besselPotential_besselPotential_apply, add_neg_cancel,
    TemperedDistribution.besselPotential_zero, ContinuousLinearMap.id_apply, map_zero] using h'

section Orthogonal

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
local notation "W" => backwardWaveWeight h δ γ A t
local notation "Z" => backwardOrthogonalBesselSlice h δ γ A t
local notation "D" => backwardOrthogonalDistribution h δ γ A t

/-- For a smooth drift and symmetric elliptic metric with a common compact spatial
remainder, a vector orthogonal to the encoded backward wave tests vanishes.
Ellipticity may have a separate uniform constant on each compact forward time interval. -/
theorem eq_zero_of_mem_orthogonal_backward_wave
    (B : ST → Space) (d : Fin 3 → Fin 3 → ST → ℝ) (b : ℝ)
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ) {K : Set Space}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    (hK : IsCompact K)
    (hB_out : ∀ s x, x ∉ K → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K → d i j (s, x) = dbase i j s)
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (hell : ∀ r ≥ a, ∃ ell > 0, ∀ s ∈ Icc a r, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a)
    (u : Lp ℂ 2 (backwardSourceMeasure a)) (L : (ST → ℂ) → ℝ → S)
    (hWave : ∀ z : ST → ℂ, ContDiff ℝ ∞ z → HasCompactSupport z →
      ∀ s x, L z s x = backwardTestWave B (backwardHalfDivergenceShift B b) d z (s, x))
    (hL : ∀ z : ST → ℂ, ContDiff ℝ ∞ z → HasCompactSupport z →
      MemLp (backwardEncode W 1 (fun p ↦ (𝓕 (L z p.1) : S) p.2)) 2 (backwardSourceMeasure a))
    (hu : u ∈ (Submodule.span ℂ (backwardEncodedTestRange h δ γ A t a L hL))ᗮ) :
    u = 0 := by
  have hB_exists (i : Fin 3) :
      ∃ f : BackwardBesselCoefficientFamily,
        (∀ s x, backwardBesselPhysicalCoefficient (f.constant s) (f.profile s) x =
          (B (s, x) i : ℂ)) ∧
        (∀ s x, backwardBesselPhysicalCoefficient (f.constantDeriv s) (f.profileDeriv s) x =
          ((fderiv ℝ B (s, x) (1, 0)) i : ℂ)) := by
    let πi := EuclideanSpace.proj (𝕜 := ℝ) i
    obtain ⟨f, hf, hft⟩ := exists_backwardBesselCoefficientFamily_of_compact_remainder
      (C := fun p ↦ B p i) (c := fun s ↦ Bbase s i)
      (πi.contDiff.comp hB) (πi.contDiff.comp hBbase) hK
      (fun s x hx ↦ congrArg πi (hB_out s x hx))
    refine ⟨f, hf, fun s x ↦ ?_⟩
    rw [hft, fderiv_drift_coordinate (hB.differentiable (by simp))]
  choose β hβ hβt using hB_exists
  have hd_exists (i j : Fin 3) :
      ∃ f : BackwardBesselCoefficientFamily, ∀ s x,
        backwardBesselPhysicalCoefficient (f.constant s) (f.profile s) x = (d i j (s, x) : ℂ) := by
    obtain ⟨f, hf, _⟩ := exists_backwardBesselCoefficientFamily_of_compact_remainder
      (hd i j) (hdbase i j) hK (hd_out i j)
    exact ⟨f, hf⟩
  choose g hg using hd_exists
  have htr (s : ℝ) (i j : Fin 3) (x : Space) :
      backwardBesselPhysicalCoefficient ((g j i).constant s) ((g j i).profile s) x =
        (d i j (s, x) : ℂ) :=
    (hg j i s x).trans (congrArg Complex.ofReal (hsymm s x j i))
  have horth (z : ST → ℂ) (hz : ContDiff ℝ ∞ z) (hzc : HasCompactSupport z) :
      inner ℂ u ((hL z hz hzc).toLp (backwardEncode W 1 (fun p ↦ (𝓕 (L z p.1) : S) p.2))) = 0 := by
    have he := (backwardOrthogonal_integral_eq_inner u (hL z hz hzc)).2
    have hpair (s : ℝ)
        (hs : Z u s =ᵐ[volume] fun ξ ↦ backwardOrthogonalBesselProfile h δ γ A t u (s, ξ)) :=
      backwardOrthogonalDistribution_pairing u hs (L z s)
    have hae := (backwardOrthogonalBesselSlice_ae ht hA u).mono fun s hs ↦ (hpair s hs).symm
    have hzero := (backwardOrthogonal_weak_adjoint_of_mem_orthogonal
      ht hA u L hL hu z hz hzc).2
    exact he.symm.trans ((integral_congr_ae hae).trans hzero)
  have hweak := backwardOrthogonal_weak_second_of_wave β g b hB
    (contDiff_backwardHalfDivergenceShift hB b) hd
    (fun s i x ↦ hβ i s x) (fun s i x ↦ hβt i s x)
    (fun s x ↦ backwardHalfDivergenceShift_eq_spatial hB s b x)
    (fun s x ↦ fderiv_backwardHalfDivergenceShift_time hB s b x)
    htr hh hδ ht hA ha u L hWave hL horth
  have hpast : ∀ᵐ s ∂(volume : Measure ℝ), s < a → Z u s = 0 := by
    refine ae_of_all _ fun s hs ↦ backwardBesselReconstruct_injective (-3) ?_
    rw [backwardBesselReconstruct_orthogonal_slice, backwardBesselReconstruct_zero_field]
    exact backwardOrthogonalDistribution_eq_zero u hs.le
  have hz : Z u =ᵐ[volume] fun _ ↦ 0 :=
    ae_eq_zero_of_backward_bessel_weak_adjoint b β g
      (fun s x i j ↦ d i j (s, x))
      (fun s i x ↦ (congrArg Complex.im (hβ i s x)).trans (Complex.ofReal_im _))
      (fun s x i j ↦ (hg i j s x).symm) hsymm
      (locallyIntegrable_backwardOrthogonalBesselSlice hh hδ ht hA ha u) hell hpast hweak
  apply eq_zero_of_ae_backwardOrthogonalDistribution_eq_zero hh hδ ht hA ha
  filter_upwards [hz] with s hs
  rw [← backwardBesselReconstruct_orthogonal_slice, hs, backwardBesselReconstruct_zero_field]

end Orthogonal

end NLW
