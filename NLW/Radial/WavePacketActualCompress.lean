module

public import NLW.Radial.WavePacketActualVector

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A smooth map of the space of a chart into the line times the sphere

Lemma 5.5, step 4 of the proof. The chart of the sphere of radius `R` is defined on a disk only, and
the line is not compact. Here the inverse of the chart is changed away from the central part `|x| ≤
M`, `|z| ≤ R / 2` to a smooth map of the whole space with values in a compact subset of the line
times the sphere. Its derivative is bounded uniformly in the chart, in `M ≥ 1` and in `R ≥ 1`, when
tangent vectors of the sphere are multiplied by `R`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def lineBump : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- A smooth function with compact support, equal to the variable on `[-1, 1]`. -/
noncomputable def wavePacketLineCut (t : ℝ) : ℝ := lineBump t * t

theorem contDiff_wavePacketLineCut : ContDiff ℝ ∞ wavePacketLineCut :=
  lineBump.contDiff.mul contDiff_id

theorem hasCompactSupport_wavePacketLineCut : HasCompactSupport wavePacketLineCut :=
  lineBump.hasCompactSupport.mul_right

theorem wavePacketLineCut_eq {t : ℝ} (ht : |t| ≤ 1) : wavePacketLineCut t = t := by
  rw [wavePacketLineCut, lineBump.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]
    exact ht), one_mul]

/-- The scaled angular coordinates, moved into the disk of radius `3 / 4`. -/
noncomputable def wavePacketDiskCut (ζ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  wavePacketDiskCutoff ζ • ζ

/-- The upper hemisphere over the plane, with the coordinates moved into the disk. -/
noncomputable def wavePacketCutGraph (ζ : EuclideanSpace ℝ (Fin 2)) : Space :=
  wavePacketGraph (wavePacketDiskCut ζ)

theorem norm_wavePacketDiskCut_lt (ζ : Plane) : ‖wavePacketDiskCut ζ‖ < 1 := by
  by_cases h : ζ ∈ tsupport wavePacketDiskCutoff
  · have h₁ : ‖wavePacketDiskCutoff ζ‖ ≤ 1 := norm_wavePacketDiskCutoff_le ζ
    rw [wavePacketDiskCut, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans_lt (norm_lt_one_of_mem_tsupport h)
  · rw [wavePacketDiskCut, image_eq_zero_of_notMem_tsupport h, zero_smul, norm_zero]
    exact one_pos

theorem contDiff_wavePacketCutGraph : ContDiff ℝ ∞ wavePacketCutGraph := by
  rw [contDiff_iff_contDiffAt]
  intro ζ
  exact (contDiffAt_wavePacketGraph (norm_wavePacketDiskCut_lt ζ)).comp ζ
    (contDiff_wavePacketDiskCutoff.smul contDiff_id).contDiffAt

theorem norm_wavePacketCutGraph (ζ : Plane) : ‖wavePacketCutGraph ζ‖ = 1 :=
  norm_wavePacketGraph (norm_wavePacketDiskCut_lt ζ)

theorem hasCompactSupport_fderiv_wavePacketCutGraph :
    HasCompactSupport (fderiv ℝ wavePacketCutGraph) := by
  refine hasCompactSupport_wavePacketDiskCutoff.of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun ζ hζ => ?_) (isClosed_tsupport _)
  by_contra h
  refine hζ ?_
  have hloc : wavePacketCutGraph =ᶠ[𝓝 ζ] fun _ => wavePacketGraph 0 := by
    filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h] with w hw
    rw [wavePacketCutGraph, wavePacketDiskCut, image_eq_zero_of_notMem_tsupport hw, zero_smul]
  rw [hloc.fderiv_eq, fderiv_const_apply]

/-- The derivative of the graph is tangent to the sphere. -/
theorem inner_fderiv_wavePacketCutGraph (ζ h : Plane) :
    ⟪wavePacketCutGraph ζ, fderiv ℝ wavePacketCutGraph ζ h⟫_ℝ = 0 := by
  have h₁ := ((contDiff_wavePacketCutGraph.differentiable (by simp)) ζ).hasFDerivAt.norm_sq
  have h₂ : (fun ζ => ‖wavePacketCutGraph ζ‖ ^ 2) = fun _ => (1 : ℝ) := funext fun ζ => by
    rw [norm_wavePacketCutGraph, one_pow]
  rw [h₂] at h₁
  have h₃ := congrArg (fun L : Plane →L[ℝ] ℝ => L h) (h₁.unique (hasFDerivAt_const 1 ζ))
  change 2 • ⟪wavePacketCutGraph ζ, fderiv ℝ wavePacketCutGraph ζ h⟫_ℝ = 0 at h₃
  simpa using h₃

/-- The map into the sphere. -/
@[expose] noncomputable def wavePacketCutDirection (p : UnitSphere) (R : ℝ) (y : Space) : Space :=
  (sphereFrame p).symm (wavePacketCutGraph (R⁻¹ • wavePacketAngular y))

/-- The map into the line. -/
@[expose] noncomputable def wavePacketCutRadial (M : ℝ) (y : Space) : ℝ :=
  M * wavePacketLineCut (M⁻¹ * y 0)

variable {p : UnitSphere} {R M : ℝ}

theorem norm_wavePacketCutDirection (p : UnitSphere) (R : ℝ) (y : Space) :
    ‖wavePacketCutDirection p R y‖ = 1 := by
  rw [wavePacketCutDirection, LinearIsometryEquiv.norm_map, norm_wavePacketCutGraph]

theorem wavePacketCutDirection_eq (hR : 0 < R) {y : Space} (hy : 2 * ‖wavePacketAngular y‖ ≤ R) :
    wavePacketCutDirection p R y = wavePacketDirection p R y := by
  have h : wavePacketDiskCutoff (R⁻¹ • wavePacketAngular y) = 1 := by
    refine wavePacketDiskCutoff_eq_one ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_iff₀ hR]
    linarith only [hy]
  rw [wavePacketCutDirection, wavePacketCutGraph, wavePacketDiskCut, h, one_smul,
    wavePacketDirection_eq_graph hR]

theorem wavePacketCutRadial_eq (hM : 0 < M) {y : Space} (hy : |y 0| ≤ M) :
    wavePacketCutRadial M y = y 0 := by
  rw [wavePacketCutRadial, wavePacketLineCut_eq, mul_inv_cancel_left₀ hM.ne']
  rw [abs_mul, abs_of_pos (inv_pos.2 hM), inv_mul_le_iff₀ hM, mul_one]
  exact hy

theorem hasFDerivAt_wavePacketCutDirection (p : UnitSphere) (R : ℝ) (y : Space) :
    HasFDerivAt (wavePacketCutDirection p R)
      ((sphereFrame p).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ wavePacketCutGraph (R⁻¹ • wavePacketAngular y)).comp
          (R⁻¹ • wavePacketAngular))) y :=
  (sphereFrame p).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
    (((contDiff_wavePacketCutGraph.differentiable (by simp)) _).hasFDerivAt.comp y
      (R⁻¹ • wavePacketAngular : Space →L[ℝ] Plane).hasFDerivAt)

theorem hasFDerivAt_wavePacketCutRadial (hM : 0 < M) (y : Space) :
    HasFDerivAt (wavePacketCutRadial M) (deriv wavePacketLineCut (M⁻¹ * y 0) •
      (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ)) y := by
  have h₁ : HasFDerivAt (fun y : Space => M⁻¹ * y 0)
      (M⁻¹ • (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ)) y :=
    (EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_mul M⁻¹
  have h₂ := (((contDiff_wavePacketLineCut.differentiable (by simp)) (M⁻¹ * y 0)).hasDerivAt
    |>.comp_hasFDerivAt y h₁).const_mul M
  refine h₂.congr_fderiv ?_
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

/-- A vector tangent to the sphere is a combination of the rotation fields. -/
theorem smallCross_smallCross {w τ : Space} (hw : ‖w‖ = 1) (hτ : ⟪w, τ⟫_ℝ = 0) :
    smallCross (smallCross w τ) w = τ := by
  have h₁ : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    rw [← Fin.sum_univ_three (fun i => w i ^ 2), ← EuclideanSpace.real_norm_sq_eq, hw, one_pow]
  have h₂ : w 0 * τ 0 + w 1 * τ 1 + w 2 * τ 2 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hτ
    simpa only [Real.inner_apply] using hτ
  ext i
  simp only [smallCross_apply]
  fin_cases i <;> simp
  · linear_combination τ 0 * h₁ - w 0 * h₂
  · linear_combination τ 1 * h₁ - w 1 * h₂
  · linear_combination τ 2 * h₁ - w 2 * h₂

end NLW
