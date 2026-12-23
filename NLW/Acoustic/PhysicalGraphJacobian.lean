module

public import NLW.Acoustic.PhysicalGraphTail
public import NLW.Acoustic.FullWave
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical graph Jacobian and trial-wave density -/

public section

namespace NLW

/-- The determinant of the identity plus the rank-one map `v ↦ ℓ v • u`. -/
theorem det_id_add_smulRight {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (ℓ : E →ₗ[ℝ] ℝ) (u : E) :
    LinearMap.det (1 + ℓ.smulRight u) = 1 + ℓ u := by
  classical
  let b := Module.finBasis ℝ E
  let c := Module.Basis.singleton Unit ℝ
  let U : ℝ →ₗ[ℝ] E := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight u
  have hU : U.comp ℓ = ℓ.smulRight u := by
    ext v
    rfl
  calc
    LinearMap.det (1 + ℓ.smulRight u) =
        (1 + LinearMap.toMatrix c b U * LinearMap.toMatrix b c ℓ).det := by
      rw [← hU, ← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_one,
        LinearMap.toMatrix_comp b c b]
    _ = (1 + LinearMap.toMatrix b c ℓ * LinearMap.toMatrix c b U).det :=
      Matrix.det_one_add_mul_comm _ _
    _ = LinearMap.det (1 + ℓ.comp U) := by
      rw [← LinearMap.toMatrix_comp c b c, ← LinearMap.toMatrix_one c, ← map_add,
        LinearMap.det_toMatrix]
    _ = 1 + ℓ u := by simp [U]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_graph_time {ψ : ℝ × E → ℝ} {z : ℝ × E}
    (hψ : DifferentiableAt ℝ ψ z) :
    fderiv ℝ (fun p => (p.1 + ψ p, p.2)) z =
      ContinuousLinearMap.id ℝ (ℝ × E) + (fderiv ℝ ψ z).smulRight (1, 0) := by
  have hg : HasFDerivAt (fun p => (p.1 + ψ p, p.2))
      ((ContinuousLinearMap.fst ℝ ℝ E + fderiv ℝ ψ z).prod
        (ContinuousLinearMap.snd ℝ ℝ E)) z :=
    (hasFDerivAt_fst.add hψ.hasFDerivAt).prodMk hasFDerivAt_snd
  rw [hg.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change (v.1 + fderiv ℝ ψ z v, v.2) =
    (v.1 + fderiv ℝ ψ z v * 1, v.2 + fderiv ℝ ψ z v • (0 : E))
  rw [mul_one, smul_zero, add_zero]

private theorem hasFDerivAt_similarityToPhysical (z : ℝ × E) :
    HasFDerivAt similarityToPhysical
      (Real.exp (-z.1) • (ContinuousLinearMap.id ℝ (ℝ × E) +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (0, -z.2))) z := by
  let q := Real.exp (-z.1)
  let D := q • -(ContinuousLinearMap.fst ℝ ℝ E)
  have hscale : HasFDerivAt (fun p : ℝ × E => Real.exp (-p.1)) D z :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).neg.exp
  have h : HasFDerivAt similarityToPhysical
      ((-D).prod (q • ContinuousLinearMap.snd ℝ ℝ E + D.smulRight z.2)) z :=
    hscale.neg.prodMk (hscale.smul hasFDerivAt_snd)
  have hD : (-D).prod (q • ContinuousLinearMap.snd ℝ ℝ E + D.smulRight z.2) =
      q • (ContinuousLinearMap.id ℝ (ℝ × E) +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (0, -z.2)) := by
    apply ContinuousLinearMap.ext
    intro v
    change (-(q * -v.1), q • v.2 + (q * -v.1) • z.2) =
      (q * (v.1 + v.1 * 0), q • (v.2 + v.1 • -z.2))
    simp only [mul_zero, add_zero, mul_neg, neg_neg, neg_smul, smul_add, smul_neg, smul_smul]
  rw [hD] at h
  exact h

/-- The signed Jacobian of the similarity-to-physical map in three spatial dimensions. -/
theorem det_fderiv_similarityToPhysical (z : ℝ × Space) :
    LinearMap.det (fderiv ℝ similarityToPhysical z).toLinearMap = Real.exp (-4 * z.1) := by
  rw [(hasFDerivAt_similarityToPhysical z).fderiv]
  change LinearMap.det (Real.exp (-z.1) •
      (1 + (LinearMap.fst ℝ ℝ Space).smulRight (0, -z.2))) = _
  rw [LinearMap.det_smul, det_id_add_smulRight, LinearMap.fst_apply, add_zero, mul_one,
    Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
  rw [show -4 * z.1 = -z.1 * (4 : ℝ) by ring, Real.exp_mul, Real.rpow_ofNat]

/-- The signed Jacobian of the physical graph map is `exp (-4 * s)` times the graph
slope, where `s = a + ψ (a, y)`. -/
theorem det_fderiv_physicalGraphMap {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : DifferentiableAt ℝ ψ z) :
    LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap =
      Real.exp (-4 * (z.1 + ψ z)) * (1 + fderiv ℝ ψ z (1, 0)) := by
  let g := fun p : ℝ × Space => (p.1 + ψ p, p.2)
  have hg : DifferentiableAt ℝ g z :=
    ((hasFDerivAt_fst.add hψ.hasFDerivAt).prodMk hasFDerivAt_snd).differentiableAt
  have hΦ := (hasFDerivAt_similarityToPhysical (g z)).differentiableAt
  change LinearMap.det (fderiv ℝ (similarityToPhysical ∘ g) z).toLinearMap = _
  rw [fderiv_comp z hΦ hg, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    det_fderiv_similarityToPhysical, show fderiv ℝ g z = _ from fderiv_graph_time hψ]
  change _ * LinearMap.det (1 + (fderiv ℝ ψ z).toLinearMap.smulRight (1, 0)) = _
  rw [det_id_add_smulRight]
  rfl

/-- For a positive graph slope, the physical volume Jacobian equals the signed Jacobian. -/
theorem abs_det_fderiv_physicalGraphMap {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < 1 + fderiv ℝ ψ z (1, 0)) :
    |LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap| =
      Real.exp (-4 * (z.1 + ψ z)) * (1 + fderiv ℝ ψ z (1, 0)) := by
  rw [det_fderiv_physicalGraphMap hψ, abs_of_pos (mul_pos (Real.exp_pos _) hw)]

/-- The factor `σ` in the trial-wave density, with graph displacement `ψH`,
rescaled mass `Tm`, and graph slope `w`. -/
@[expose] noncomputable def trialDensitySigma (α ψH Tm w : ℝ) : ℝ :=
  Real.exp (-2 * (1 - α) * ψH) * Tm ^ (2 + 2 * α) * w

/-- The trial-wave density in graph coordinates uses the amplitude `(m / H) ^ α`
and the rate `bδ = 1 - α - α * δ`. -/
theorem physical_graph_trial_density_eq {ψ : ℝ × Space → ℝ} {z : ℝ × Space}
    {h m α δ : ℝ} (hh : 0 < h) (hm : 0 < m)
    (hψ : DifferentiableAt ℝ ψ z) (hw : 0 < 1 + fderiv ℝ ψ z (1, 0)) :
    let A := (m / acousticScale h δ z.1) ^ α
    let bδ := 1 - α - α * δ
    let σ := trialDensitySigma α (ψ z) (Real.exp (-(z.1 + ψ z)) * m)
      (1 + fderiv ℝ ψ z (1, 0))
    m ^ 2 * A ^ 2 * |LinearMap.det (fderiv ℝ (physicalGraphMap ψ) z).toLinearMap| =
      h ^ (-2 * α) * Real.exp (-2 * bδ * z.1) * σ := by
  dsimp only
  rw [abs_det_fderiv_physicalGraphMap hψ hw, acousticScale, trialDensitySigma]
  have hH : 0 < h * Real.exp (-δ * z.1) := mul_pos hh (Real.exp_pos _)
  have hA : ((m / (h * Real.exp (-δ * z.1))) ^ α) ^ 2 =
      (m / (h * Real.exp (-δ * z.1))) ^ (2 * α) := by
    rw [mul_comm (2 : ℝ), Real.rpow_mul (div_nonneg hm.le hH.le), Real.rpow_two]
  have hpow : (m / (h * Real.exp (-δ * z.1))) ^ (2 * α) =
      m ^ (2 * α) * (h ^ (-2 * α) * Real.exp ((-δ * z.1) * (-2 * α))) := by
    rw [div_eq_mul_inv, Real.mul_rpow hm.le (inv_nonneg.mpr hH.le),
      ← Real.rpow_neg_eq_inv_rpow, Real.mul_rpow hh.le (Real.exp_pos _).le,
      ← Real.exp_mul]
    simp only [neg_mul]
  rw [hA, hpow, Real.mul_rpow (Real.exp_pos _).le hm.le, ← Real.exp_mul,
    Real.rpow_add hm, Real.rpow_two]
  have hexp :
      Real.exp ((-δ * z.1) * (-2 * α)) * Real.exp (-4 * (z.1 + ψ z)) =
        Real.exp (-2 * (1 - α - α * δ) * z.1) *
          Real.exp (-2 * (1 - α) * ψ z) *
            Real.exp (-(z.1 + ψ z) * (2 + 2 * α)) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  calc
    _ = h ^ (-2 * α) * (m ^ 2 * m ^ (2 * α)) *
        (Real.exp ((-δ * z.1) * (-2 * α)) * Real.exp (-4 * (z.1 + ψ z))) *
        (1 + fderiv ℝ ψ z (1, 0)) := by ring
    _ = _ := by rw [hexp]; ring

end NLW

end
