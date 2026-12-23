module

public import NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FiniteClock
import all NLW.Acoustic.FiniteFlowCharts
import Mathlib.Tactic.NormNum

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Vec" => Fin 6 → ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "E" => (ℝ × ℝ) × Space
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem finiteAcousticPhysical_ordered_of_gradient_eq
    {J ε : ℝ} (hJ : J ≠ 0) (Ω : ℝ × ℝ)
    (g : List Letter → C(X, Vec))
    (hG : ∀ w : List Letter, w.length < 2 → ∀ j : Letter,
      HasDerivAt (fun u => (g w).comp (finiteAcousticTangentialFlow J j u))
        (g (j :: w)) 0)
    (hgrad : ∀ (θ : ℝ × ℝ) (y : UnitSphere) (j : Fin 4),
      (finiteGraphWeight ε j)⁻¹ *
        g [] (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) j.succ.succ =
        fderiv ℝ (fun z => finiteAcousticAmbientLift (g []) z 0) (θ, y)
          (acousticPhysicalSectionGenerators J Ω (y : Space) j.succ).2)
    (θ : ℝ × ℝ) (y : UnitSphere) :
    let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
    let W : Fin 4 → Vec := finiteAcousticClockDirections Ω (fun j => g [j] x)
    let Q (i j : Fin 4) := (finiteGraphWeight ε j)⁻¹ * W i j.succ.succ
    let H (w : E) := finiteAcousticAmbientLift (g []) w 0
    let Y (w : E) (i : Fin 4) := (acousticPhysicalSectionGenerators J Ω w.2 i.succ).2
    (∀ i j : Fin 4,
      Q i j = fderiv ℝ (fun w => fderiv ℝ H w (Y w j)) (θ, y) (Y (θ, y) i)) ∧
    (∀ i : Fin 4, Q i 0 = Q 0 i) ∧
    (∀ j : Fin 3, ∑ i : Fin 3, shiftedRotationKernel (y : Space) i *
      Q i.succ j.succ = 0) := by
  intro x W Q H Y
  let z : E := (θ, (y : Space))
  let D (j : Fin 4) (w : E) := fderiv ℝ H w (Y w j)
  have hd : ∀ j : Letter,
      HasDerivAt (fun u => (g []).comp (finiteAcousticTangentialFlow J j u))
        (g [j]) 0 :=
    hG [] (by simp)
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hz : z.2 ≠ 0 := by
    change (y : Space) ≠ 0
    intro h
    rw [h, norm_zero] at hy
    exact zero_ne_one hy
  have hU : ContDiffAt ℝ 2 (finiteAcousticAmbientLift (g [])) z :=
    (contDiffOn_finiteAcousticAmbientLift_of_words (r := 2) hJ g hG).contDiffAt
      (isOpen_ambientDomain.mem_nhds hz)
  have hH : ContDiffAt ℝ 2 H z := by
    let L : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    exact L.contDiff.contDiffAt.comp z hU
  have hW (i : Fin 4) :
      W i = fderiv ℝ (finiteAcousticAmbientLift (g [])) z (Y z i) :=
    finiteAcousticPhysical_words_apply_eq_fderiv hJ Ω θ y (g [])
      (fun j => g [j]) hd i
  have hY (j : Fin 4) : Differentiable ℝ (fun w => Y w j) := by
    have h := (contDiff_acousticPhysicalSectionGenerators J Ω j.succ).comp
      (contDiff_const (c := (0 : ℝ)) |>.prodMk
        (show ContDiff ℝ ∞ (id : E → E) from contDiff_id))
    exact h.snd.differentiable (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (by norm_num : 1 + 1 ≤ (2 : ℕ∞ω))).differentiableAt
      (by norm_num : (1 : ℕ∞ω) ≠ 0)
  have hD (j : Fin 4) : DifferentiableAt ℝ (D j) z :=
    hdf.clm_apply (hY j z)
  have hordered (i j : Fin 4) : Q i j = fderiv ℝ (D j) z (Y z i) := by
    obtain ⟨c, hc0, hcSphere, hcDeriv⟩ := exists_finiteAcousticPhysical_orbit J Ω θ y i
    have hc0z : c 0 = z := hc0
    have hc : HasDerivAt c (Y (c 0) i) 0 := hcDeriv 0
    have hUd : DifferentiableAt ℝ (finiteAcousticAmbientLift (g [])) (c 0) := by
      rw [hc0z]
      exact hU.differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have hUc :
        HasDerivAt (fun r => finiteAcousticAmbientLift (g []) (c r)) (W i) 0 := by
      have hcomp := hUd.hasFDerivAt.comp_hasDerivAt 0 hc
      rw [hc0z] at hcomp
      rw [hW i]
      simpa only [Function.comp_def] using! hcomp
    let L : Vec →L[ℝ] ℝ := ContinuousLinearMap.proj j.succ.succ
    have hLc :
        HasDerivAt (fun r => finiteAcousticAmbientLift (g []) (c r) j.succ.succ)
          (W i j.succ.succ) 0 :=
      L.hasFDerivAt.comp_hasDerivAt 0 hUc
    have hagree :
        (fun r => D j (c r)) =
          (fun r => (finiteGraphWeight ε j)⁻¹ *
            finiteAcousticAmbientLift (g []) (c r) j.succ.succ) := by
      funext r
      have hn := hcSphere r
      let yr : UnitSphere :=
        ⟨(c r).2, by simpa [UnitSphere, Metric.mem_sphere, dist_eq_norm] using hn⟩
      have hdir : finiteAcousticDirection (c r).2 = yr :=
        finiteAcousticDirection_eq yr
      have hlift :
          finiteAcousticAmbientLift (g []) (c r) =
            g [] ((((c r).1.1 : UnitAddCircle), ((c r).1.2 : UnitAddCircle)), yr) := by
        simp [finiteAcousticAmbientLift, hdir]
      rw [hlift]
      exact (hgrad (c r).1 yr j).symm
    have hQc : HasDerivAt (fun r => D j (c r)) (Q i j) 0 := by
      rw [hagree]
      exact hLc.const_mul ((finiteGraphWeight ε j)⁻¹)
    have hDc : HasDerivAt (fun r => D j (c r)) (fderiv ℝ (D j) z (Y z i)) 0 := by
      have hDj : DifferentiableAt ℝ (D j) (c 0) := by
        rw [hc0z]
        exact hD j
      have hcomp := hDj.hasFDerivAt.comp_hasDerivAt 0 hc
      rw [hc0z] at hcomp
      simpa only [Function.comp_def] using! hcomp
    exact hQc.unique hDc
  refine ⟨hordered, ?_, ?_⟩
  · intro i
    have hm : fderiv ℝ (D i) z (Y z 0) = fderiv ℝ (D 0) z (Y z i) :=
      finiteAcousticPhysical_mixed_clock_eq J Ω H z hH i
    exact (hordered i 0).trans (hm.symm.trans (hordered 0 i).symm)
  · intro j
    have hrot : ∑ i : Fin 3, shiftedRotationKernel (y : Space) i *
        g [Sum.inr i] x j.succ.succ.succ = 0 :=
      sum_physicalWord_rotation hJ θ y (g []) (fun l => g [l]) hd j.succ.succ.succ
    calc
      (∑ i : Fin 3, shiftedRotationKernel (y : Space) i * Q i.succ j.succ) =
          ∑ i : Fin 3, (finiteGraphWeight ε j.succ)⁻¹ *
            (shiftedRotationKernel (y : Space) i * g [Sum.inr i] x j.succ.succ.succ) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        have hWi : W i.succ = g [Sum.inr i] x := by
          simp only [W, finiteAcousticClockDirections_succ]
        change shiftedRotationKernel (y : Space) i *
            ((finiteGraphWeight ε j.succ)⁻¹ * W i.succ j.succ.succ.succ) = _
        rw [hWi, mul_left_comm]
      _ = 0 := by
        rw [← Finset.mul_sum, hrot, mul_zero]

end NLW
