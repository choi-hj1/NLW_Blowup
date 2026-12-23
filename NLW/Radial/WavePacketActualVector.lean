module

public import NLW.Radial.WavePacketActualLift
public import NLW.Radial.PrincipalSmallExp

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translations and rotations in a chart

Lemma 5.5, step 4 of the proof (the vector fields `∂ₓ` and the scaled rotations in a chart). The
generator of the translation of the line with speed `a` and of the rotation with vector `v / R` is,
in a chart of the sphere of radius `R`, a field of first order. Here its value on the direction of
the chart and the derivative of the half density are computed.
-/

public section

open Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "b[" j "]" => EuclideanSpace.basisFun (Fin 3) ℝ j

/-- The derivative of a field on the line times the sphere along the translation with speed
`a` and the rotation with vector `v / R`. -/
@[expose] noncomputable def wavePacketFlowDeriv (R a : ℝ) (v : Space) (f : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  fderiv ℝ f z (a, R⁻¹ • smallCross v z.2)

/-- The cross product is bounded by the product of the norms. -/
theorem norm_smallCross_le (v z : Space) : ‖smallCross v z‖ ≤ ‖v‖ * ‖z‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq v,
    EuclideanSpace.real_norm_sq_eq z]
  simp only [Fin.sum_univ_three, smallCross_apply]
  change (v 1 * z 2 - v 2 * z 1) ^ 2 + (v 2 * z 0 - v 0 * z 2) ^ 2 +
    (v 0 * z 1 - v 1 * z 0) ^ 2 ≤ _
  have h := sq_nonneg (v 0 * z 0 + v 1 * z 1 + v 2 * z 2)
  linarith only [h, show (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) =
    (v 1 * z 2 - v 2 * z 1) ^ 2 + (v 2 * z 0 - v 0 * z 2) ^ 2 + (v 0 * z 1 - v 1 * z 0) ^ 2 +
      (v 0 * z 0 + v 1 * z 1 + v 2 * z 2) ^ 2 by ring]

/-- The rotation field of a chart in the frame of the chart, at unit scale. -/
@[expose] noncomputable def wavePacketTangent (p : UnitSphere) (v : Space) (w : Space) : Space :=
  sphereFrame p (smallCross v ((sphereFrame p).symm w))

theorem norm_wavePacketTangent_le (p : UnitSphere) (v w : Space) :
    ‖wavePacketTangent p v w‖ ≤ ‖v‖ * ‖w‖ := by
  rw [wavePacketTangent, LinearIsometryEquiv.norm_map]
  exact (norm_smallCross_le _ _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem inner_wavePacketTangent (p : UnitSphere) (v w : Space) :
    ⟪w, wavePacketTangent p v w⟫_ℝ = 0 := by
  rw [wavePacketTangent, ← (sphereFrame p).symm.inner_map_map,
    LinearIsometryEquiv.symm_apply_apply, inner_smallCross_self]

/-- The derivative of the graph of the sphere in the direction of the first two components of
a tangent vector is this vector. -/
theorem hasDerivAt_wavePacketGraph {ζ : Plane} (hζ : ‖ζ‖ < 1) {T : Space}
    (hT : ⟪wavePacketGraph ζ, T⟫_ℝ = 0) :
    HasDerivAt (fun s : ℝ => wavePacketGraph (ζ + s • !₂[T 0, T 1])) T 0 := by
  let η : Plane := !₂[T 0, T 1]
  have hpos : 0 < 1 - ‖ζ‖ ^ 2 := by
    have := pow_lt_one₀ (norm_nonneg ζ) hζ two_ne_zero
    linarith only [this]
  have hline : HasDerivAt (fun s : ℝ => ζ + s • η) η 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add ζ
  have h₀ : ζ + (0 : ℝ) • η = ζ := by rw [zero_smul, add_zero]
  have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (1 - ‖ζ + s • η‖ ^ 2)) (T 2) 0 := by
    have h₁ := (hline.norm_sq.const_sub 1).sqrt (by rw [h₀]; exact hpos.ne')
    refine h₁.congr_deriv ?_
    rw [h₀]
    have hs : 0 < Real.sqrt (1 - ‖ζ‖ ^ 2) := Real.sqrt_pos.2 hpos
    have h₂ : ζ 0 * T 0 + ζ 1 * T 1 + Real.sqrt (1 - ‖ζ‖ ^ 2) * T 2 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three] at hT
      simp only [Real.inner_apply] at hT
      exact hT
    have h₃ : ⟪ζ, η⟫_ℝ = ζ 0 * T 0 + ζ 1 * T 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Real.inner_apply]
      rfl
    rw [h₃, div_eq_iff (by positivity)]
    linarith only [h₂]
  have hc (i : Fin 2) : HasDerivAt (fun s : ℝ => (ζ + s • η) i) (η i) 0 :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  have hpi : HasDerivAt (fun s : ℝ => fun i : Fin 3 => wavePacketGraph (ζ + s • η) i)
      (fun i => T i) 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    exacts [hc 0, hc 1, hsq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt 0 hpi

/-- The components of the field of a flow in a chart. -/
@[expose] noncomputable def wavePacketVector (p : UnitSphere) (R a : ℝ) (v y : Space) : Space :=
  !₂[a, wavePacketTangent p v (wavePacketGraph (R⁻¹ • wavePacketAngular y)) 0,
    wavePacketTangent p v (wavePacketGraph (R⁻¹ • wavePacketAngular y)) 1]

variable {p : UnitSphere} {R a : ℝ} {v y : Space}

private theorem norm_scaled_lt (hR : 0 < R) (hy : ‖wavePacketAngular y‖ < R) :
    ‖R⁻¹ • wavePacketAngular y‖ < 1 := by
  rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_lt_iff₀ hR, mul_one]

theorem norm_wavePacketGraph {ζ : Plane} (hζ : ‖ζ‖ < 1) : ‖wavePacketGraph ζ‖ = 1 := by
  have hpos : 0 ≤ 1 - ‖ζ‖ ^ 2 := by
    have := pow_lt_one₀ (norm_nonneg ζ) hζ two_ne_zero
    linarith only [this]
  have h : ‖wavePacketGraph ζ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change ζ 0 ^ 2 + ζ 1 ^ 2 + Real.sqrt (1 - ‖ζ‖ ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt hpos, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (h.trans (one_pow 2).symm)

/-- Along the field of a flow the direction of a chart moves by the rotation. -/
theorem hasDerivAt_wavePacketDirection (hR : 0 < R) (hy : ‖wavePacketAngular y‖ < R) :
    HasDerivAt (fun s : ℝ => wavePacketDirection p R (y + s • wavePacketVector p R a v y))
      (R⁻¹ • smallCross v (wavePacketDirection p R y)) 0 := by
  let ζ : Plane := R⁻¹ • wavePacketAngular y
  let T : Space := wavePacketTangent p v (wavePacketGraph ζ)
  have hT : ⟪wavePacketGraph ζ, R⁻¹ • T⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_wavePacketTangent, mul_zero]
  have h := (sphereFrame p).symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt 0 (hasDerivAt_wavePacketGraph (norm_scaled_lt hR hy) hT)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
  · dsimp only
    rw [wavePacketDirection_eq_graph hR]
    change _ = (sphereFrame p).symm _
    refine congrArg (fun z => (sphereFrame p).symm (wavePacketGraph z)) ?_
    ext i
    fin_cases i
    · change R⁻¹ * (y 1 + s * T 0) = R⁻¹ * y 1 + s * (R⁻¹ * T 0)
      ring
    · change R⁻¹ * (y 2 + s * T 1) = R⁻¹ * y 2 + s * (R⁻¹ * T 1)
      ring
  · change (sphereFrame p).symm (R⁻¹ • T) = _
    rw [map_smul, wavePacketDirection_eq_graph hR]
    exact congrArg _ ((sphereFrame p).symm_apply_apply _)

theorem norm_wavePacketVector_le (hR : 0 < R) (hy : ‖wavePacketAngular y‖ < R) (ha : |a| ≤ 1)
    (hv : ‖v‖ ≤ 1) : ‖wavePacketVector p R a v y‖ ≤ 3 := by
  let T := wavePacketTangent p v (wavePacketGraph (R⁻¹ • wavePacketAngular y))
  have hT (i : Fin 3) : ‖T i‖ ≤ 1 := by
    refine (PiLp.norm_apply_le T i).trans ((norm_wavePacketTangent_le p v _).trans ?_)
    rwa [norm_wavePacketGraph (norm_scaled_lt hR hy), mul_one]
  have h : wavePacketVector p R a v y =
      ∑ i, (wavePacketVector p R a v y) i • b[i] := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three]
  rw [h]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans_eq ?_)
  · rw [norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one i, mul_one]
    fin_cases i
    exacts [ha, hT 0, hT 1]
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- The half density has a derivative bounded uniformly in the radius. -/
theorem exists_fderiv_wavePacketHalfDensity_le : ∃ B ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → ∀ y : Space,
    2 * ‖wavePacketAngular y‖ < R → ‖fderiv ℝ (wavePacketHalfDensity R) y‖ ≤ B := by
  have hJ (ζ : Plane) (h : ‖ζ‖ < 1) :
      ContDiffAt ℝ ∞ (fun ζ => (chartInvHalfDensity 1 ζ)⁻¹) ζ :=
    (contDiffAt_chartInvHalfDensity' h).inv (chartInvHalfDensity_pos h).ne'
  obtain ⟨B, hB, hb⟩ := exists_wavePacket_scaled_jets (contDiff_wavePacketDiskCutoff_smul hJ)
    (hasCompactSupport_wavePacketDiskCutoff.smul_right) 1
  refine ⟨B, hB, fun {R} hR y hy => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hloc : wavePacketHalfDensity R =ᶠ[𝓝 y] fun y => ContinuousLinearMap.id ℝ ℝ
      (wavePacketDiskCutoff (R⁻¹ • wavePacketAngular y) •
        (chartInvHalfDensity 1 (R⁻¹ • wavePacketAngular y))⁻¹) := by
    filter_upwards [(isOpen_lt (wavePacketAngular.continuous.norm.const_mul 2)
      continuous_const).mem_nhds hy] with w hw
    have hw' : 2 * ‖wavePacketAngular w‖ < R := hw
    have h₁ : ‖R⁻¹ • wavePacketAngular w‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR₀.le), inv_mul_le_iff₀ hR₀]
      linarith only [hw']
    rw [wavePacketDiskCutoff_eq_one h₁, one_smul, wavePacketHalfDensity_eq_scale hR₀]
    rfl
  rw [hloc.fderiv_eq, ← norm_iteratedFDeriv_one]
  refine (hb (ContinuousLinearMap.id ℝ ℝ) hR 1 le_rfl y).trans ?_
  exact mul_le_of_le_one_left hB ContinuousLinearMap.norm_id_le

theorem one_le_wavePacketHalfDensity (hR : 0 < R) (hy : ‖wavePacketAngular y‖ < R) :
    1 ≤ wavePacketHalfDensity R y := by
  have h₀ := chartInvHalfDensity_pos hy
  rw [wavePacketHalfDensity, one_le_inv₀ h₀, chartInvHalfDensity]
  refine Real.rpow_le_one (chartHeightFactor_pos_of_lt hy).le ?_ (by norm_num)
  rw [chartHeightFactor, sub_le_self_iff]
  positivity

end NLW
