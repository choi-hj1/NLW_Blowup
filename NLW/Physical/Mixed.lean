module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Mixed derivatives of a smooth scalar field -/

public section

open Filter InnerProductSpace
open scoped ContDiff Topology

namespace NLW

private noncomputable abbrev timePart : ((ℝ × Space) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1, 0)

private noncomputable abbrev spacePart : ((ℝ × Space) →L[ℝ] ℝ) →L[ℝ] (Space →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Space (ℝ × Space) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Space)

private noncomputable abbrev gradientPart : ((ℝ × Space) →L[ℝ] ℝ) →L[ℝ] Space :=
  (toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp spacePart

private theorem timeSlice (t : ℝ) (x : Space) :
    HasDerivAt (fun s : ℝ => (s, x)) (1, 0) t :=
  (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)

private theorem spaceSlice (t : ℝ) (x : Space) :
    HasFDerivAt (fun y : Space => (t, y)) (ContinuousLinearMap.inr ℝ ℝ Space) x :=
  (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)

private theorem eventually_partial_derivatives {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) :
    ∀ᶠ z in 𝓝 (t, x),
      deriv (fun s => u s z.2) z.1 = timePart (fderiv ℝ (Function.uncurry u) z) ∧
      gradient (u z.1) z.2 = gradientPart (fderiv ℝ (Function.uncurry u) z) := by
  have hOne : ContDiffAt ℝ 1 (Function.uncurry u) (t, x) := hu.of_le (by simp)
  filter_upwards [hOne.eventually (by simp)] with z hz
  have hf := (hz.differentiableAt (by simp)).hasFDerivAt
  have ht := hf.comp_hasDerivAt z.1 (timeSlice z.1 z.2)
  have hx : HasFDerivAt (u z.1)
      ((fderiv ℝ (Function.uncurry u) z).comp (ContinuousLinearMap.inr ℝ ℝ Space)) z.2 := by
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      hf.comp z.2 (spaceSlice z.1 z.2)
  refine ⟨ht.deriv, ?_⟩
  rw [gradient, hx.fderiv]
  rfl

/-- The time derivative of a jointly smooth scalar field is jointly smooth. -/
theorem contDiffAt_time_deriv {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => deriv (fun s => u s z.2) z.1) (t, x) := by
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry u)) (t, x) :=
    hu.fderiv_right (by simp)
  exact (timePart.contDiff.contDiffAt.comp (t, x) hdf).congr_of_eventuallyEq
    ((eventually_partial_derivatives hu).mono fun _ hz => hz.1)

/-- The spatial gradient of a jointly smooth scalar field is jointly smooth. -/
theorem contDiffAt_spatial_gradient {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Space => gradient (u z.1) z.2) (t, x) := by
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ (Function.uncurry u)) (t, x) :=
    hu.fderiv_right (by simp)
  exact (gradientPart.contDiff.contDiffAt.comp (t, x) hdf).congr_of_eventuallyEq
    ((eventually_partial_derivatives hu).mono fun _ hz => hz.2)

/-- The time derivative of the spatial gradient is the spatial gradient of the
time derivative. The two directional derivatives agree by symmetry of the Hessian. -/
theorem hasDerivAt_spatial_gradient {u : ℝ → Space → ℝ} {t : ℝ} {x : Space}
    (hu : ContDiffAt ℝ ∞ (Function.uncurry u) (t, x)) :
    HasDerivAt (fun s => gradient (u s) x) (gradient (fun y => deriv (fun s => u s y) t) x) t := by
  let D := fderiv ℝ (Function.uncurry u)
  let H := fderiv ℝ D (t, x)
  have hdf : ContDiffAt ℝ 1 D (t, x) := hu.fderiv_right (by simp)
  have hD : HasFDerivAt D H (t, x) := (hdf.differentiableAt (by simp)).hasFDerivAt
  have hpartials := eventually_partial_derivatives hu
  have hvelocityEq : (fun z : ℝ × Space => deriv (fun s => u s z.2) z.1) =ᶠ[𝓝 (t, x)]
      fun z => timePart (D z) := hpartials.mono fun _ hz => hz.1
  have hgradientEq : (fun z : ℝ × Space => gradient (u z.1) z.2) =ᶠ[𝓝 (t, x)]
      fun z => gradientPart (D z) := hpartials.mono fun _ hz => hz.2
  have hvel : HasFDerivAt (fun y => deriv (fun s => u s y) t)
      ((timePart.comp H).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    ((timePart.hasFDerivAt.comp (t, x) hD).comp x (spaceSlice t x)).congr_of_eventuallyEq
      (hvelocityEq.comp_tendsto (spaceSlice t x).continuousAt)
  have hgrad : HasDerivAt (fun s => gradient (u s) x) (gradientPart (H (1, 0))) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply] using
      ((gradientPart.hasFDerivAt.comp (t, x) hD).comp_hasDerivAt t
        (timeSlice t x)).congr_of_eventuallyEq
          (hgradientEq.comp_tendsto (timeSlice t x).continuousAt)
  have hsym : IsSymmSndFDerivAt ℝ (Function.uncurry u) (t, x) := hu.isSymmSndFDerivAt (by simp)
  have hswap : gradient (fun y => deriv (fun s => u s y) t) x = gradientPart (H (1, 0)) := by
    rw [gradient, hvel.fderiv]
    change (toDual ℝ Space).symm ((timePart.comp H).comp (ContinuousLinearMap.inr ℝ ℝ Space)) =
      (toDual ℝ Space).symm ((H (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ Space))
    congr 1
    ext y
    exact hsym.eq (0, y) (1, 0)
  rw [hswap]
  exact hgrad

end NLW

end
