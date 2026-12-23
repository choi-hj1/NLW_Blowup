module

public import NLW.Angular.ChartDilation
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith

/-! # Square-normalized chart cutoffs for the joined shell

Finitely many inner caps cover the sphere. Ambient bumps supported in the
larger caps give a smooth square normalization on a neighborhood of the
sphere. The shell cutoffs use the same angular functions at every radius.
-/

public section

open MeasureTheory Metric Set
open scoped BigOperators ContDiff

namespace NLW

/-- The cap bump has inner radius `r / 2` and outer radius `r`. -/
noncomputable def joinedChartCapBump {r : ℝ} (hr : 0 < r) (p : UnitSphere) :
    ContDiffBump (p : Space) :=
  ⟨r / 2, r, half_pos hr, half_lt_self hr⟩

/-- The squared sum used to normalize the cap bumps. -/
noncomputable def joinedChartCoverEnergy {r : ℝ} (I : Finset UnitSphere)
    (hr : 0 < r) (x : Space) : ℝ :=
  ∑ p ∈ I, (joinedChartCapBump hr p x) ^ 2

/-- The ambient normalized cutoff, with zero assigned to unused centers. -/
noncomputable def joinedChartCoverCutoff {r : ℝ} (I : Finset UnitSphere)
    (hr : 0 < r) (p : UnitSphere) (x : Space) : ℝ := by
  classical
  exact if p ∈ I then joinedChartCapBump hr p x / Real.sqrt (joinedChartCoverEnergy I hr x)
    else 0

/-- Restriction of the ambient cutoff to the shell direction. -/
noncomputable def joinedChartShellCutoff {r : ℝ} (I : Finset UnitSphere)
    (hr : 0 < r) (p : UnitSphere) (z : UnitSphere × ℝ) : ℝ :=
  joinedChartCoverCutoff I hr p (z.1 : Space)

theorem exists_finset_joinedChartCap_cover {r : ℝ} (hr : 0 < r) :
    ∃ I : Finset UnitSphere, ∀ x : UnitSphere, ∃ p ∈ I, dist x p < r / 2 := by
  let instCompactSpaceJoinedChartCover : CompactSpace UnitSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
  obtain ⟨I, hI⟩ := CompactSpace.elim_nhds_subcover
    (fun p : UnitSphere => ball p (r / 2))
    (fun p => isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
  refine ⟨I, fun x => ?_⟩
  have hx : x ∈ ⋃ p ∈ I, ball p (r / 2) := by
    simpa only [hI, Set.top_eq_univ] using (mem_univ x : x ∈ (univ : Set UnitSphere))
  obtain ⟨p, hp⟩ := mem_iUnion.mp hx
  obtain ⟨hpI, hpx⟩ := mem_iUnion.mp hp
  exact ⟨p, hpI, mem_ball.mp hpx⟩

theorem one_le_joinedChartCoverEnergy {r : ℝ} (I : Finset UnitSphere) (hr : 0 < r)
    (hI : ∀ x : UnitSphere, ∃ p ∈ I, dist x p < r / 2) (x : UnitSphere) :
    1 ≤ joinedChartCoverEnergy I hr (x : Space) := by
  obtain ⟨p, hp, hxp⟩ := hI x
  have hd : dist (x : Space) (p : Space) ≤ r / 2 := hxp.le
  have hone : joinedChartCapBump hr p (x : Space) = 1 :=
    (joinedChartCapBump hr p).one_of_mem_closedBall (mem_closedBall.mpr hd)
  have hle : (joinedChartCapBump hr p (x : Space)) ^ 2 ≤
      joinedChartCoverEnergy I hr (x : Space) :=
    Finset.single_le_sum (f := fun q => (joinedChartCapBump hr q (x : Space)) ^ 2)
      (fun q _ => sq_nonneg _) hp
  simpa only [hone, one_pow] using hle

private theorem contDiff_joinedChartCoverEnergy {r : ℝ} (I : Finset UnitSphere)
    (hr : 0 < r) : ContDiff ℝ ∞ (joinedChartCoverEnergy I hr) := by
  unfold joinedChartCoverEnergy
  exact ContDiff.sum fun p _ => (joinedChartCapBump hr p).contDiff.pow 2

theorem contDiffOn_joinedChartCoverCutoff {r : ℝ} (I : Finset UnitSphere)
    (hr : 0 < r) (p : UnitSphere) :
    ContDiffOn ℝ ∞ (joinedChartCoverCutoff I hr p)
      {x | 0 < joinedChartCoverEnergy I hr x} := by
  classical
  by_cases hp : p ∈ I
  · have hcut : joinedChartCoverCutoff I hr p =
        fun x => joinedChartCapBump hr p x / Real.sqrt (joinedChartCoverEnergy I hr x) := by
      funext x
      rw [joinedChartCoverCutoff, ite_eq_left hp]
    rw [hcut]
    have he : ContDiffOn ℝ ∞ (joinedChartCoverEnergy I hr)
        {x | 0 < joinedChartCoverEnergy I hr x} :=
      (contDiff_joinedChartCoverEnergy I hr).contDiffOn
    exact (joinedChartCapBump hr p).contDiff.contDiffOn.div
      (he.sqrt fun x hx => (show 0 < joinedChartCoverEnergy I hr x from hx).ne')
      (fun x hx => (Real.sqrt_pos.2 (show 0 < joinedChartCoverEnergy I hr x from hx)).ne')
  · have hcut : joinedChartCoverCutoff I hr p = fun _ => 0 := by
      funext x
      rw [joinedChartCoverCutoff, ite_eq_right hp]
    rw [hcut]
    exact contDiff_const.contDiffOn

/-- Each ambient derivative of the normalized cutoff is bounded on the sphere. -/
theorem exists_bound_iteratedFDeriv_joinedChartCoverCutoff {r : ℝ}
    (I : Finset UnitSphere) (hr : 0 < r)
    (hpos : ∀ x : UnitSphere, 0 < joinedChartCoverEnergy I hr (x : Space))
    (p : UnitSphere) (n : ℕ) :
    ∃ C : ℝ, ∀ x : UnitSphere,
      ‖iteratedFDeriv ℝ n (joinedChartCoverCutoff I hr p) (x : Space)‖ ≤ C := by
  have hopen : IsOpen {x | 0 < joinedChartCoverEnergy I hr x} :=
    isOpen_lt continuous_const (contDiff_joinedChartCoverEnergy I hr).continuous
  have hcont := ContinuousOn.continuousOn_iteratedFDeriv
    (contDiffOn_joinedChartCoverCutoff I hr p) hopen (k := n) (by simp)
  have hsub : sphere (0 : Space) 1 ⊆ {x | 0 < joinedChartCoverEnergy I hr x} :=
    fun x hx => hpos ⟨x, hx⟩
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Space) 1).exists_bound_of_continuousOn
    (hcont.mono hsub)
  exact ⟨C, fun x => hC (x : Space) x.property⟩

private theorem mem_frameChartUnitHemisphere_of_dist_le {r : ℝ} (hr : r < 1)
    {p x : UnitSphere} (hx : dist (x : Space) (p : Space) ≤ r) :
    x ∈ frameChartUnitHemisphere p := by
  rw [dist_eq_norm] at hx
  have hcoord := PiLp.norm_apply_le (sphereFrame p ((x : Space) - (p : Space))) (2 : Fin 3)
  rw [Real.norm_eq_abs, (sphereFrame p).norm_map, map_sub, PiLp.sub_apply,
    sphereFrame_apply_center] at hcoord
  change |sphereFrame p (x : Space) 2 - 1| ≤ ‖(x : Space) - (p : Space)‖ at hcoord
  have hlower := (neg_le_abs (sphereFrame p (x : Space) 2 - 1)).trans (hcoord.trans hx)
  change 0 < sphereFrame p (x : Space) 2
  linarith only [hlower, hr]

theorem joinedChartShellCutoff_eq_zero_of_notMem {r : ℝ} (I : Finset UnitSphere)
    (hr : 0 < r) (hr₁ : r < 1) (p : UnitSphere) (z : UnitSphere × ℝ)
    (hz : z.1 ∉ frameChartUnitHemisphere p) : joinedChartShellCutoff I hr p z = 0 := by
  classical
  by_cases hp : p ∈ I
  · have hd : r ≤ dist (z.1 : Space) (p : Space) :=
      le_of_not_gt fun h => hz (mem_frameChartUnitHemisphere_of_dist_le hr₁ h.le)
    have hb : joinedChartCapBump hr p (z.1 : Space) = 0 :=
      (joinedChartCapBump hr p).zero_of_le_dist hd
    rw [joinedChartShellCutoff, joinedChartCoverCutoff, ite_eq_left hp, hb, zero_div]
  · simp only [joinedChartShellCutoff, joinedChartCoverCutoff, ite_eq_right hp]

theorem sum_sq_joinedChartShellCutoff_eq_one {r : ℝ} (I : Finset UnitSphere)
    (hr : 0 < r) (z : UnitSphere × ℝ)
    (hz : 0 < joinedChartCoverEnergy I hr (z.1 : Space)) :
    ∑ p ∈ I, (joinedChartShellCutoff I hr p z) ^ 2 = 1 := by
  classical
  calc
    _ = ∑ p ∈ I, (joinedChartCapBump hr p (z.1 : Space)) ^ 2 /
        (Real.sqrt (joinedChartCoverEnergy I hr (z.1 : Space))) ^ 2 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [joinedChartShellCutoff, joinedChartCoverCutoff, ite_eq_left hp, div_pow]
    _ = joinedChartCoverEnergy I hr (z.1 : Space) /
        (Real.sqrt (joinedChartCoverEnergy I hr (z.1 : Space))) ^ 2 :=
      (Finset.sum_div I _ _).symm
    _ = 1 := by rw [Real.sq_sqrt hz.le, div_self hz.ne']

/-- Section 5.4, (5.40). A finite cap cover gives measurable cutoffs bounded by one, vanishing off
their chart hemispheres, with squared sum one on the entire shell. The positive squared sum also
gives the neighborhood smoothness and derivative bounds for the ambient cutoffs. -/
theorem exists_joinedChartCover {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    ∃ I : Finset UnitSphere,
      (∀ x : UnitSphere, ∃ p ∈ I, dist x p < r / 2) ∧
      (∀ x : UnitSphere, 0 < joinedChartCoverEnergy I hr (x : Space)) ∧
      (∀ p, Measurable (joinedChartShellCutoff I hr p)) ∧
      (∀ p z, |joinedChartShellCutoff I hr p z| ≤ 1) ∧
      (∀ p z, z.1 ∉ frameChartUnitHemisphere p → joinedChartShellCutoff I hr p z = 0) ∧
      (∀ z, ∑ p ∈ I, (joinedChartShellCutoff I hr p z) ^ 2 = 1) ∧
      (∀ S : ℝ, ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ),
        ∑ p ∈ I, (joinedChartShellCutoff I hr p z) ^ 2 ≤ 1) ∧
      (∀ S a b : ℝ, ∀ᵐ z ∂(physicalSphereArea S).prod (volume : Measure ℝ),
        z.2 ∈ Ioc a b → ∑ p ∈ I, (joinedChartShellCutoff I hr p z) ^ 2 = 1) := by
  classical
  obtain ⟨I, hI⟩ := exists_finset_joinedChartCap_cover hr
  have hpos (x : UnitSphere) : 0 < joinedChartCoverEnergy I hr (x : Space) :=
    zero_lt_one.trans_le (one_le_joinedChartCoverEnergy I hr hI x)
  have hsum (z : UnitSphere × ℝ) :
      ∑ p ∈ I, (joinedChartShellCutoff I hr p z) ^ 2 = 1 :=
    sum_sq_joinedChartShellCutoff_eq_one I hr z (hpos z.1)
  refine ⟨I, hI, hpos, ?_, ?_, joinedChartShellCutoff_eq_zero_of_notMem I hr hr₁,
    hsum, ?_, ?_⟩
  · intro p
    have hproj : Continuous (fun z : UnitSphere × ℝ => (z.1 : Space)) :=
      continuous_subtypeVal.comp continuous_fst
    have hc : Continuous (joinedChartShellCutoff I hr p) :=
      (contDiffOn_joinedChartCoverCutoff I hr p).continuousOn.comp_continuous hproj
        (fun z => hpos z.1)
    exact hc.measurable
  · intro p z
    by_cases hp : p ∈ I
    · have hle : (joinedChartShellCutoff I hr p z) ^ 2 ≤
          ∑ q ∈ I, (joinedChartShellCutoff I hr q z) ^ 2 :=
        Finset.single_le_sum (f := fun q => (joinedChartShellCutoff I hr q z) ^ 2)
          (fun q _ => sq_nonneg _) hp
      apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
      simpa only [sq_abs, one_pow] using hle.trans_eq (hsum z)
    · simpa only [joinedChartShellCutoff, joinedChartCoverCutoff, ite_eq_right hp, abs_zero]
        using (zero_le_one : (0 : ℝ) ≤ 1)
  · intro S
    exact Filter.Eventually.of_forall fun z => (hsum z).le
  · intro S a b
    exact Filter.Eventually.of_forall fun z _ => hsum z

end NLW
