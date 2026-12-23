module

public import NLW.Scalar.Volterra
import NLW.Scalar.FlowSubdivision
import NLW.Scalar.SmoothComposition
import NLW.Scalar.SmoothFixed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Joint smoothness of the complete flow

The rescaled trajectory solves a Volterra fixed-point equation on the space of
continuous paths on the unit interval. Smoothness on a uniform short interval
extends to all real times by the flow law.
-/

public section

open Function
open scoped ContDiff NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Z : E → E}

/-- Rescaled trajectories depend continuously on time and initial state in the supremum norm. -/
theorem continuous_completeFlowPath (hZ : ContDiff ℝ 1 Z) (hcompact : HasCompactSupport Z) :
    Continuous (uncurry (completeFlowPath hZ hcompact)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [uncurry_def, completeFlowPath_apply]
  exact (continuous_completeFlow hZ hcompact).comp
    ((continuous_fst.fst.mul (continuous_subtypeVal.comp continuous_snd)).prodMk continuous_fst.snd)

/-- The rescaled path is jointly smooth at each parameter for which the absolute time
times a global Lipschitz constant of the vector field is less than one. -/
theorem contDiffAt_completeFlowPath (hZ : ContDiff ℝ 1 Z) (hcompact : HasCompactSupport Z)
    (hZsmooth : ContDiff ℝ ∞ Z) {K : ℝ≥0} (hK : LipschitzWith K Z) {t : ℝ} {x : E}
    (ht : |t| * (K : ℝ) < 1) :
    ContDiffAt ℝ ∞ (uncurry (completeFlowPath hZ hcompact)) (t, x) := by
  let V := C(unitInterval, E)
  let post : V → V := fun u ↦ (⟨Z, hZ.continuous⟩ : C(E, E)).comp u
  let F : (ℝ × E) × V → V := fun q ↦
    ContinuousMap.const unitInterval q.1.2 + q.1.1 • volterraIntegral (post q.2)
  have hpost : ContDiff ℝ ∞ post := contDiff_continuousMap_postcomp hZsmooth
  let const : E →L[ℝ] V := ContinuousLinearMap.const ℝ unitInterval
  have hF : ContDiff ℝ ∞ F :=
    (const.contDiff.comp contDiff_fst.snd).add
      (contDiff_fst.fst.smul
        ((hpost.comp contDiff_snd).continuousLinearMap_comp volterraIntegral))
  have hLpost : LipschitzWith K post := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦
      (ContinuousMap.dist_le (mul_nonneg K.coe_nonneg dist_nonneg)).2 fun r ↦ ?_
    exact (hK.dist_le_mul (u r) (v r)).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist r) K.coe_nonneg)
  let integral : V →L[ℝ] V := volterraIntegral
  have hLint : LipschitzWith 1 integral :=
    integral.lipschitzWith_of_opNorm_le norm_volterraIntegral_le
  have hLsmul : LipschitzWith ‖t‖₊ (fun u : V ↦ t • u) := lipschitzWith_smul t
  have hLstep : LipschitzWith (‖t‖₊ * K) (fun u : V ↦ t • integral (post u)) := by
    simpa only [mul_one, Function.comp_def] using (hLsmul.comp hLint).comp hLpost
  have hLF : LipschitzWith (‖t‖₊ * K) (fun u ↦ F ((t, x), u)) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    change dist (ContinuousMap.const unitInterval x + t • integral (post u))
      (ContinuousMap.const unitInterval x + t • integral (post v)) ≤
      ((‖t‖₊ * K : ℝ≥0) : ℝ) * dist u v
    rw [dist_add_left]
    exact hLstep.dist_le_mul u v
  refine contDiffAt_fixed_point_of_lipschitzOnWith hF.contDiffAt
    (continuous_completeFlowPath hZ hcompact).continuousAt
    (Filter.Eventually.of_forall fun q ↦ ?_) Filter.univ_mem hLF.lipschitzOnWith ?_
  · exact completeFlowPath_eq_const_add_smul_volterraIntegral hZ hcompact q.1 q.2
  · simpa only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs] using ht

/-- The complete flow of a smooth compactly supported vector field on a finite-dimensional
real normed space is jointly smooth in time and initial state. -/
theorem contDiff_completeFlow (hZ : ContDiff ℝ 1 Z) (hcompact : HasCompactSupport Z)
    (hZsmooth : ContDiff ℝ ∞ Z) :
    ContDiff ℝ ∞ (uncurry (completeFlow hZ hcompact)) := by
  obtain ⟨K, hK⟩ := hZ.lipschitzWith_of_hasCompactSupport hcompact one_ne_zero
  have hpos : 0 < (K : ℝ) + 1 := add_pos_of_nonneg_of_pos K.coe_nonneg zero_lt_one
  refine contDiff_flow_of_local (δ := 1 / ((K : ℝ) + 1)) (div_pos zero_lt_one hpos)
    (completeFlow_add hZ hcompact) fun t x ht ↦ ?_
  have hsmall : |t| * (K : ℝ) < 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg t)).trans_lt
      ((lt_div_iff₀ hpos).mp ht)
  have hpath := contDiffAt_completeFlowPath hZ hcompact hZsmooth hK hsmall (x := x)
  let eval : C(unitInterval, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (1 : unitInterval)
  have heval : ContDiffAt ℝ ∞ (eval ∘ uncurry (completeFlowPath hZ hcompact)) (t, x) :=
    eval.contDiff.contDiffAt.comp (t, x) hpath
  have heq : eval ∘ uncurry (completeFlowPath hZ hcompact) =
      uncurry (completeFlow hZ hcompact) := by
    funext p
    change completeFlowPath hZ hcompact p.1 p.2 1 = completeFlow hZ hcompact p.1 p.2
    simp only [completeFlowPath_apply, Set.Icc.coe_one, mul_one]
  rwa [heq] at heval

end NLW
