module

public import NLW.Acoustic.VanishCloseRayGeomPhase
public import NLW.Acoustic.OuterPhysicalPhaseBounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase bounds in terms of the first two derivatives of the profile

Theorem 2 (Section 6.4). All quantities in (2.7), (2.8) and (2.9) are values of the first derivative
and of the symmetric second derivative of the profile `G` at the point, on the directions of the
slow time, of `κ` and of the sphere of radius `J`. The covariant Hessian on this sphere has one more
term, the normal derivative divided by `J²`.
-/

public section

noncomputable section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {J κ : ℝ} {n : UnitSphere} {G : Profile → ℝ}

/-- The second derivative of a profile, as a function of two directions. -/
@[expose] def outerPhaseSecond (G : Profile → ℝ) (p v w : Profile) : ℝ :=
  fderiv ℝ (fderiv ℝ G) p v w

theorem outerPhaseSecond_symm {p : Profile} (hG : ContDiffAt ℝ 2 G p) (v w : Profile) :
    outerPhaseSecond G p v w = outerPhaseSecond G p w v :=
  hG.isSymmSndFDerivAt (by simp) v w

private theorem differentiableAt_first {p : Profile} (hG : ContDiffAt ℝ 2 G p) :
    DifferentiableAt ℝ (fderiv ℝ G) p :=
  (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- The derivative of a first derivative in a fixed direction. -/
theorem fderiv_outerPhase_first {p : Profile} (hG : ContDiffAt ℝ 2 G p) (v w : Profile) :
    fderiv ℝ (fun q ↦ fderiv ℝ G q v) p w = outerPhaseSecond G p w v := by
  rw [(((differentiableAt_first hG).hasFDerivAt).clm_apply (hasFDerivAt_const v p)).fderiv]
  simp [outerPhaseSecond]

/-- The derivative of the radial coefficient. -/
theorem fderiv_outerPhase_radial {p : Profile} (hG : ContDiffAt ℝ 2 G p) (w : Profile) :
    fderiv ℝ (phaseGraphRadial G) p w = 2 * outerPhaseSecond G p w (0, 1, 0) := by
  have h : DifferentiableAt ℝ (fun q ↦ fderiv ℝ G q (0, 1, 0)) p :=
    (differentiableAt_first hG).clm_apply (differentiableAt_const _)
  have h₁ : fderiv ℝ (phaseGraphRadial G) p =
      (2 : ℝ) • fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1, 0)) p := (h.hasFDerivAt.const_smul (2 : ℝ)).fderiv
  rw [h₁]
  change 2 * fderiv ℝ (fun q ↦ fderiv ℝ G q (0, 1, 0)) p w = _
  rw [fderiv_outerPhase_first hG]

/-- The gradient of the radial coefficient on the sphere of radius `J`. -/
theorem norm_outerPhase_gradient_radial_le {A : ℝ} (hA : 0 ≤ A)
    (hG : ContDiffAt ℝ 2 G (0, κ, (n : Space)))
    (h : ∀ v : Space, ⟪(n : Space), v⟫_ℝ = 0 →
      |2 * outerPhaseSecond G (0, κ, (n : Space)) (0, 0, J⁻¹ • v) (0, 1, 0)| ≤ A * ‖v‖) :
    ‖phaseGraphAngularGradient J (phaseGraphRadial G) 0 κ n‖ ≤ A :=
  norm_phaseGraphAngularGradient_le_of_tangent hA (differentiableAt_profile_first hG).2
    fun v hv ↦ by
      rw [fderiv_outerPhase_radial hG]
      exact h v hv

/-- The gradient of the derivative in `a` on the sphere of radius `J`. -/
theorem norm_outerPhase_gradient_slow_le {A : ℝ} (hA : 0 ≤ A)
    (hG : ContDiffAt ℝ 2 G (0, κ, (n : Space)))
    (h : ∀ v : Space, ⟪(n : Space), v⟫_ℝ = 0 →
      |outerPhaseSecond G (0, κ, (n : Space)) (0, 0, J⁻¹ • v) (1, 0, 0)| ≤ A * ‖v‖) :
    ‖phaseGraphAngularGradient J (fun q ↦ fderiv ℝ G q (1, 0, 0)) 0 κ n‖ ≤ A :=
  norm_phaseGraphAngularGradient_le_of_tangent hA (differentiableAt_profile_first hG).1
    fun v hv ↦ by
      rw [fderiv_outerPhase_first hG]
      exact h v hv

/-- The covariant Hessian on the sphere of radius `J`. -/
theorem inner_outerPhase_hessian (hG : ContDiffAt ℝ 2 G (0, κ, (n : Space))) {Y e : Space}
    (hY : ⟪(n : Space), Y⟫_ℝ = 0) (he : ⟪(n : Space), e⟫_ℝ = 0) :
    ⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ =
      outerPhaseSecond G (0, κ, (n : Space)) (0, 0, J⁻¹ • Y) (0, 0, J⁻¹ • e) -
        J⁻¹ ^ 2 * ⟪Y, e⟫_ℝ * fderiv ℝ G (0, κ, (n : Space)) (0, 0, (n : Space)) := by
  have hn : (n : Space) ≠ 0 := ne_zero_of_mem_unit_sphere n
  have hG' : ContDiffAt ℝ 2 G (0, κ, (sphereNormalize (n : Space) : Space)) := by
    rwa [sphereNormalize_coe]
  have h := fderiv_inner_phaseGraphAngularGradient_normalized_apply (J := J) hn hG' (0, 0, Y) e
  have hW := differentiableAt_phaseGraphAngular (J := J) hn hG'
  have hs := hW.hasFDerivAt.comp (n : Space)
    ((hasFDerivAt_const (0 : ℝ) (n : Space)).prodMk
      ((hasFDerivAt_const κ (n : Space)).prodMk (hasFDerivAt_id (n : Space))))
  have e₁ : rayGeomHess J G 0 κ n Y = J⁻¹ • fderiv ℝ (fun z : Profile ↦
      phaseGraphAngularGradient J G z.1 z.2.1 (sphereNormalize z.2.2)) (0, κ, (n : Space))
        (0, 0, Y) := congrArg (J⁻¹ • ·) (DFunLike.congr_fun hs.fderiv Y)
  have e₂ : fderiv ℝ (fun z : Profile ↦ ⟪phaseGraphAngularGradient J G z.1 z.2.1
      (sphereNormalize z.2.2), e⟫_ℝ) (0, κ, (n : Space)) (0, 0, Y) =
        ⟪fderiv ℝ (fun z : Profile ↦ phaseGraphAngularGradient J G z.1 z.2.1
          (sphereNormalize z.2.2)) (0, κ, (n : Space)) (0, 0, Y), e⟫_ℝ := by
    rw [(hW.hasFDerivAt.inner ℝ (hasFDerivAt_const e _)).fderiv]
    simp
  rw [e₂] at h
  rw [e₁, real_inner_smul_left, h]
  simp only [sphereNormalize_coe, norm_eq_of_mem_sphere, inv_one, one_smul, hY, he, zero_smul,
    sub_zero, add_zero]
  have hs₁ (v : Space) : ((0, 0, J⁻¹ • v) : Profile) = J⁻¹ • ((0, 0, v) : Profile) := by simp
  have hs₂ : ((0, 0, -(⟪Y, e⟫_ℝ • (n : Space))) : Profile) =
      (-⟪Y, e⟫_ℝ) • ((0, 0, (n : Space)) : Profile) := by simp
  rw [outerPhaseSecond, hs₁, hs₁, hs₂, map_smul, map_smul, map_smul]
  simp only [smul_apply, smul_eq_mul]
  ring

end NLW
