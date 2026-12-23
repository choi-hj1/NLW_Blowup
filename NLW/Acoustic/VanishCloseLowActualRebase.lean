module

public import NLW.Acoustic.VanishCloseLowActualBasicData
public import NLW.Acoustic.VanishCloseLowActualJoint

import NLW.Acoustic.GraphJoinAdjointRebase
import all NLW.Scalar.LevelPhysicalTests
import NLW.Scalar.AdjointTimeRebase
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Translation of the displacements to positive times

(8.1), and step 2 of the proof of Theorem 5 (the translation of the time). The tests are supported
in the times after `a`, where the coefficients are the values of the limiting symbols. The
translation by `a` replaces the scale `h` by `h exp (-δ a)` and keeps the norms and the residual.

* `vanishCloseLowActualDisplacements_rebase`: the translated sequence of displacements.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

private theorem l2_rebase (a : ℝ) (f : CT → ℂ) :
    scalarL2Norm (f ∘ adjointTimeRebase a) = scalarL2Norm f := by
  unfold scalarL2Norm
  rw [Measure.volume_eq_prod]
  congr 1
  exact (measurePreserving_adjointTimeRebase volume a).integral_comp
    (adjointTimeRebase a).toMeasurableEquiv.measurableEmbedding (fun x ↦ ‖f x‖ ^ 2)

private theorem contDiff_shift (a : ℝ) :
    ContDiff ℝ ∞ fun x : CT ↦ levelPhysicalCoordinates (adjointTimeRebase a x) :=
  levelPhysicalCoordinates.contDiff.comp ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)

variable {K : Set Space} {y₀ : Space} {κ D δ c C₁ : ℝ} {a : ℕ → ℝ} {p : ℕ} {P : ℝ → ℝ}
  {m : ℕ → Fin 3 → Fin 3 → ST → ℝ} {d : ℕ → ST → Space} {W : ℕ → ST → ℝ} {h : ℕ → ℝ} {v : ℕ → CT → ℂ}

/-- (8.1) and (8.2). The translations by times `a n` of displacements which are supported in the
times after `a n` are a sequence of displacements at positive times. Assumed are the bounds of the
translated coefficients, the bounds of the potential, the bound `h exp (-δ (a n)) ≤ 1`, the bracket
bound, and the vanishing of the scale, of the `L²` norm and of the residual. -/
theorem vanishCloseLowActualDisplacements_rebase (hy₀ : y₀ ∉ K)
    (hd : ∀ n i, ContDiff ℝ ∞ fun z ↦ d n z i)
    (hsym : ∀ n i j, m n i j = m n j i)
    (hext : ∀ n (z : ST), z.2 ∉ K →
      d n z = 0 ∧ vanishCloseLowActualJointMetric (m n) z = ContinuousLinearMap.id ℝ Space)
    (hgeo : ∀ n, VanishCloseLowActualGeometry K y₀ κ D δ
      (fun t y ↦ vanishCloseLowActualJointMetric (m n) (t + a n, y))
      (fun t y ↦ fderiv ℝ (vanishCloseLowActualJointMetric (m n)) (t + a n, y) (1, 0))
      (fun t y ↦ d n (t + a n, y)) (carrierScale (carrierScale (h n) δ (a n)) δ)
      (fun t ↦ 1 / (δ * carrierScale (carrierScale (h n) δ (a n)) δ t)))
    (hrate : ∀ n, VanishCloseLowActualField K y₀ D fun t y ↦ fderiv ℝ (d n) (t + a n, y) (1, 0))
    (hderiv : ∀ n t y, HasDerivAt (fun s ↦ d n (s + a n, y)) (fderiv ℝ (d n) (t + a n, y) (1, 0)) t)
    (hW : ∀ n, ContDiff ℝ ∞ (W n)) (hWD : ∀ n z, |W n z| ≤ D)
    (hWK : ∀ n (z : ST), z.2 ∉ K → W n z = 0)
    (hh : ∀ n, 0 < h n) (hh₁ : ∀ n, carrierScale (h n) δ (a n) ≤ 1)
    (hh₀ : Tendsto (fun n ↦ carrierScale (h n) δ (a n)) atTop (𝓝 0))
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hvc : ∀ n, HasCompactSupport (v n))
    (hva : ∀ n, ∀ x ∈ tsupport (v n), a n < x.1) (hvb : ∀ n, adjointBracketNorm (v n) ≤ C₁)
    (hv₀ : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0))
    (hres : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator
      (fun i x ↦ d n (levelPhysicalCoordinates x) i) (fun i j x ↦ m n i j (levelPhysicalCoordinates x))
      (fun x ↦ (carrierScale (h n) δ x.1)⁻¹ ^ 2 * (p * P (1 / (δ * carrierScale (h n) δ x.1)) ^ (p - 1)) +
        W n (levelPhysicalCoordinates x)) c (v n))) atTop (𝓝 0)) :
    VanishCloseLowActualDisplacements K y₀ κ D δ c C₁ p P
      (fun n t y ↦ vanishCloseLowActualJointMetric (m n) (t + a n, y))
      (fun n t y ↦ fderiv ℝ (vanishCloseLowActualJointMetric (m n)) (t + a n, y) (1, 0))
      (fun n t y ↦ d n (t + a n, y)) (fun n t y ↦ fderiv ℝ (d n) (t + a n, y) (1, 0))
      (fun n ↦ carrierScale (h n) δ (a n))
      (fun n t ↦ 1 / (δ * carrierScale (carrierScale (h n) δ (a n)) δ t))
      (fun n i x ↦ d n (levelPhysicalCoordinates (adjointTimeRebase (a n) x)) i)
      (fun n i j x ↦ m n i j (levelPhysicalCoordinates (adjointTimeRebase (a n) x)))
      (fun n x ↦ W n (levelPhysicalCoordinates (adjointTimeRebase (a n) x)))
      (fun n ↦ v n ∘ adjointTimeRebase (a n)) := by
  have htest (n : ℕ) := adjointTimeRebase_test (hv n) (hvc n) (hva n)
  exact
    { geometry := hgeo
      metric_exterior := fun n t ↦ (hext n (t + a n, y₀) hy₀).2
      drift_exterior := fun n t ↦ (hext n (t + a n, y₀) hy₀).1
      drift_rate := hrate
      hasDerivAt_drift := hderiv
      drift_smooth := fun n i ↦ (hd n i).comp (contDiff_shift (a n))
      drift_eq := fun n i y ↦ rfl
      metric_eq := fun n i j y ↦
        (vanishCloseLowActualJointMetric_single (m n) (y.1 + a n, WithLp.toLp 2 y.2) i j).symm
      symmetric := fun n i j ↦ by rw [hsym n i j]
      potential_smooth := fun n ↦ (hW n).comp (contDiff_shift (a n))
      potential_le := fun n y ↦ hWD n _
      potential_exterior := fun n y hy ↦ hWK n (y.1 + a n, WithLp.toLp 2 y.2) hy
      scale_pos := fun n ↦ mul_pos (hh n) (Real.exp_pos _)
      scale_le := hh₁
      tendsto_scale := hh₀
      smooth := fun n ↦ (htest n).1
      compact := fun n ↦ (htest n).2.1
      start := fun n ↦ (htest n).2.2
      bracket_le := fun n ↦ (graph_join_basic_norms_rebase (h n) δ (a n) (v n)).1.trans_le (hvb n)
      tendsto_displacement := hv₀.congr fun n ↦ (l2_rebase (a n) (v n)).symm
      tendsto_residual := hres.congr fun n ↦ by
        refine (l2_rebase (a n) _).symm.trans (congrArg scalarL2Norm ?_)
        refine (scalarShiftedOperator_adjointTimeRebase (a n) _ _ _ c (v n)).symm.trans ?_
        unfold vanishCloseLowActualResidual
        refine congrArg (fun V ↦ scalarShiftedOperator _ _ V c (v n ∘ adjointTimeRebase (a n))) ?_
        funext x
        have e : carrierScale (h n) δ (x.1 + a n) = carrierScale (carrierScale (h n) δ (a n)) δ x.1 :=
          carrierScale_adjointTimeRebase (h n) δ (a n) x.1
        change (carrierScale (h n) δ (x.1 + a n))⁻¹ ^ 2 *
          (p * P (1 / (δ * carrierScale (h n) δ (x.1 + a n))) ^ (p - 1)) + _ = _
        rw [e] }

end NLW
