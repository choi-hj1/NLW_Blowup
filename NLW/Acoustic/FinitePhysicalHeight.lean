module

public import NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NormNum

public section

namespace NLW

noncomputable section

open Filter
open scoped BigOperators ContDiff Topology

local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => AcousticPhysicalDirection

/-- The height differential recovers the radial component of a physical direction
from its section velocity. -/
theorem acousticPhysicalHeight_fderiv_sectionVelocity
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (J : ℝ) (Ω : ℝ × ℝ) (height : P → ℝ) (x : P)
    (hrate : mode.heightRate ε (acousticPhysicalHeightSpeed mode ε height x) ≠ 0)
    (d : E) :
    fderiv ℝ height x
        (acousticPhysicalSectionVelocity mode ε J Ω
          (acousticPhysicalHeightSpeed mode ε height x)
          (acousticPhysicalSectionGradient J Ω height x) x.2.2 d) =
      d.1.1 := by
  let speed := acousticPhysicalHeightSpeed mode ε height x
  let shear := acousticPhysicalSectionGradient J Ω height x
  let W := acousticPhysicalTangentialColumns ε x.2.2
  let r := mode.heightRate ε speed
  let D := fderiv ℝ height x
  have hr : r ≠ 0 := hrate
  have hD : D (1, (0, 0), 0) = r :=
    (heightRate_acousticPhysicalHeightSpeed mode hε height x).symm
  change D (acousticPhysicalSectionVelocity mode ε J Ω speed shear x.2.2 d) = d.1.1
  simp only [acousticPhysicalSectionVelocity, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, map_sum, map_smul, smul_eq_mul]
  rw [Fin.sum_univ_succ]
  change
    r⁻¹ * (d.1.1 - (∑ k : Fin 4, shear k • W k) d) * D (1, (0, 0), 0) +
      (∑ k : Fin 4, W k d * shear k) = d.1.1
  simp only [FunLike.coe_sum, Finset.sum_apply]
  change
    r⁻¹ * (d.1.1 - (∑ k : Fin 4, shear k * W k d)) * D (1, (0, 0), 0) +
      (∑ k : Fin 4, W k d * shear k) = d.1.1
  rw [hD, mul_comm (r⁻¹), mul_assoc, inv_mul_cancel₀ hr, mul_one]
  rw [show (∑ k : Fin 4, W k d * shear k) = ∑ k : Fin 4, shear k * W k d from
    Finset.sum_congr rfl (fun k _ => mul_comm (W k d) (shear k))]
  exact sub_add_cancel _ _

/-- If the height rates along two differentiable fields are locally constant,
the height differential annihilates the difference of their mixed derivatives. -/
theorem acousticPhysicalHeight_fderiv_mixed_eq
    {h : P → ℝ} {V W : P → P} {x : P}
    (hh : ContDiffAt ℝ 2 h x)
    (hV : DifferentiableAt ℝ V x) (hW : DifferentiableAt ℝ W x)
    (hVloc : (fun y => fderiv ℝ h y (V y)) =ᶠ[𝓝 x]
      (fun _ => fderiv ℝ h x (V x)))
    (hWloc : (fun y => fderiv ℝ h y (W y)) =ᶠ[𝓝 x]
      (fun _ => fderiv ℝ h x (W x))) :
    fderiv ℝ h x (fderiv ℝ W x (V x)) =
      fderiv ℝ h x (fderiv ℝ V x (W x)) := by
  have hdh : DifferentiableAt ℝ (fderiv ℝ h) x :=
    (hh.fderiv_right (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hVzero : fderiv ℝ (fun y => fderiv ℝ h y (V y)) x = 0 :=
    ((hasFDerivAt_const (fderiv ℝ h x (V x)) x).congr_of_eventuallyEq
      (by simpa only [Filter.EventuallyEq, eq_comm] using hVloc)).fderiv
  have hWzero : fderiv ℝ (fun y => fderiv ℝ h y (W y)) x = 0 :=
    ((hasFDerivAt_const (fderiv ℝ h x (W x)) x).congr_of_eventuallyEq
      (by simpa only [Filter.EventuallyEq, eq_comm] using hWloc)).fderiv
  rw [fderiv_clm_apply hdh hV] at hVzero
  rw [fderiv_clm_apply hdh hW] at hWzero
  have hWV := congrArg (fun L : P →L[ℝ] ℝ => L (V x)) hWzero
  have hVW := congrArg (fun L : P →L[ℝ] ℝ => L (W x)) hVzero
  change fderiv ℝ h x (fderiv ℝ W x (V x)) +
    fderiv ℝ (fderiv ℝ h) x (V x) (W x) = 0 at hWV
  change fderiv ℝ h x (fderiv ℝ V x (W x)) +
    fderiv ℝ (fderiv ℝ h) x (W x) (V x) = 0 at hVW
  rw [hh.isSymmSndFDerivAt (by norm_num) (V x) (W x)] at hWV
  exact add_right_cancel (hWV.trans hVW.symm)

/-- At nonzero height rate, the second projection and the height differential
together determine a section vector. -/
theorem acousticPhysicalSectionPoint_eq_of_snd_eq_of_height_fderiv_eq
    (mode : FiniteGraphNormalization) (ε : ℝ) (height : P → ℝ) (x : P)
    (hrate : mode.heightRate ε (acousticPhysicalHeightSpeed mode ε height x) ≠ 0)
    {u v : P} (hsnd : u.2 = v.2)
    (hheight : fderiv ℝ height x u = fderiv ℝ height x v) :
    u = v := by
  have hradial : fderiv ℝ height x (1, (0, 0), 0) ≠ 0 := by
    intro hz
    cases mode <;>
      simp [FiniteGraphNormalization.heightRate, acousticPhysicalHeightSpeed, hz] at hrate
  have hdecomp : u = (u.1 - v.1) • ((1, (0, 0), 0) : P) + v := by
    apply Prod.ext
    · change u.1 = (u.1 - v.1) * 1 + v.1
      rw [mul_one, sub_add_cancel]
    · change u.2 = (u.1 - v.1) • (0 : (ℝ × ℝ) × Space) + v.2
      rw [smul_zero, zero_add, hsnd]
  have he := congrArg (fun w : P => fderiv ℝ height x w) hdecomp
  change fderiv ℝ height x u =
    fderiv ℝ height x ((u.1 - v.1) • ((1, (0, 0), 0) : P) + v) at he
  rw [hheight, map_add, map_smul, smul_eq_mul] at he
  have hz : (u.1 - v.1) * fderiv ℝ height x (1, (0, 0), 0) = 0 :=
    add_right_cancel (he.symm.trans (zero_add _).symm)
  exact Prod.ext (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hradial)) hsnd

end

end NLW
