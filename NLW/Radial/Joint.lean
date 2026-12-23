module

public import NLW.Radial.Residual
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # Joint smoothness of the radial residual -/

public section

open scoped ContDiff

namespace NLW

/-- The radial residual is smooth jointly in its parameter, radius, and density. -/
theorem contDiff_joint_radialResidual :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × C(unitInterval, ℝ) =>
      radialResidual q.1.1 (q.1.2, q.2)) := by
  have hArgs : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × C(unitInterval, ℝ) => (q.1.2, q.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have hParam : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × C(unitInterval, ℝ) => q.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hZero := (contDiff_radialResidual 0).comp hArgs
  have hOne := (contDiff_radialResidual 1).comp hArgs
  have hAffine : (fun q : (ℝ × ℝ) × C(unitInterval, ℝ) =>
      radialResidual q.1.1 (q.1.2, q.2)) = fun q =>
      radialResidual 0 (q.1.2, q.2) +
        q.1.1 • (radialResidual 1 (q.1.2, q.2) - radialResidual 0 (q.1.2, q.2)) := by
    funext q
    ext t
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, radialResidual_apply]
    ring
  rw [hAffine]
  exact hZero.add (hParam.smul (hOne.sub hZero))

end NLW
