module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Tactic.Linarith

/-! # Complete flows of compactly supported vector fields

A bounded Lipschitz vector field has solutions on every finite time interval.
Uniqueness identifies their restrictions and gives the group law for the resulting flow.
-/

public section

open Function Metric Set
open scoped ContDiff NNReal Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_flow_on_Icc [CompleteSpace E] {Z : E → E} {K M : ℝ≥0}
    (hK : LipschitzWith K Z) (hM : ∀ x, ‖Z x‖ ≤ M) (c : E) {T : ℝ} (hT : 0 < T) :
    ∃ A : E × ℝ → E,
      (∀ x ∈ closedBall c 1, A (x, 0) = x ∧
        ∀ t ∈ Icc (-T) T, HasDerivWithinAt (fun u ↦ A (x, u))
          (Z (A (x, t))) (Icc (-T) T) t) ∧
      ContinuousOn A (closedBall c 1 ×ˢ Icc (-T) T) := by
  let t₀ : Icc (-T) T := ⟨0, ⟨neg_nonpos.mpr hT.le, hT.le⟩⟩
  let R : ℝ≥0 := M * ⟨T, hT.le⟩ + 1
  have hPL : IsPicardLindelof (fun _ ↦ Z) t₀ c R 1 M K :=
    IsPicardLindelof.of_time_independent (fun x _ ↦ hM x) hK.lipschitzOnWith (by
      change (M : ℝ) * max (T - 0) (0 - -T) ≤ ((M : ℝ) * T + 1) - 1
      simp)
  exact hPL.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn

private theorem eqOn_solution_Icc {Z : E → E} {K : ℝ≥0} (hK : LipschitzWith K Z)
    {T : ℝ} (hT : 0 < T) {f g : ℝ → E} (h₀ : f 0 = g 0)
    (hf : ∀ t ∈ Icc (-T) T, HasDerivWithinAt f (Z (f t)) (Icc (-T) T) t)
    (hg : ∀ t ∈ Icc (-T) T, HasDerivWithinAt g (Z (g t)) (Icc (-T) T) t) :
    EqOn f g (Icc (-T) T) :=
  ODE_solution_unique_of_mem_Icc
    (v := fun _ ↦ Z) (s := fun _ ↦ univ) (fun _ _ ↦ hK.lipschitzOnWith)
    (show (0 : ℝ) ∈ Ioo (-T) T from ⟨neg_neg_of_pos hT, hT⟩)
    (HasDerivWithinAt.continuousOn hf)
    (fun t ht ↦ (hf t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ ↦ mem_univ _)
    (HasDerivWithinAt.continuousOn hg)
    (fun t ht ↦ (hg t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ ↦ mem_univ _) h₀

/-- A bounded globally Lipschitz autonomous field on a real Banach space has a unique
trajectory on the whole real time axis for each initial value. -/
theorem existsUnique_global_solution_of_lipschitzWith [CompleteSpace E]
    {Z : E → E} {K M : ℝ≥0} (hK : LipschitzWith K Z) (hM : ∀ x, ‖Z x‖ ≤ M) (x : E) :
    ∃! f : ℝ → E, f 0 = x ∧ ∀ t, HasDerivAt f (Z (f t)) t := by
  have hlocal (T : {T : ℝ // 0 < T}) :
      ∃ f : ℝ → E, f 0 = x ∧
        ∀ t ∈ Icc (-↑T) ↑T, HasDerivWithinAt f (Z (f t)) (Icc (-↑T) ↑T) t := by
    obtain ⟨A, hA, _⟩ := exists_flow_on_Icc hK hM x T.property
    exact ⟨fun t ↦ A (x, t), hA x (mem_closedBall_self zero_le_one)⟩
  choose f hf using hlocal
  let radius (t : ℝ) : {T : ℝ // 0 < T} := ⟨|t| + 1, by linarith [abs_nonneg t]⟩
  let g (t : ℝ) := f (radius t) t
  have hmem (t : ℝ) : t ∈ Ioo (-↑(radius t)) ↑(radius t) := by
    change -(|t| + 1) < t ∧ t < |t| + 1
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have heq (T : {T : ℝ // 0 < T}) : EqOn g (f T) (Icc (-↑T) ↑T) := by
    intro t ht
    let R : ℝ := min (radius t : ℝ) T
    have hR : 0 < R := lt_min (radius t).property T.property
    have hr : R ≤ radius t := min_le_left _ _
    have hT : R ≤ T := min_le_right _ _
    have hs (u : ℝ) (hu : R ≤ u) : Icc (-R) R ⊆ Icc (-u) u :=
      Icc_subset_Icc (neg_le_neg hu) hu
    have ht' : t ∈ Icc (-R) R :=
      ⟨neg_le.mp (le_min (neg_le.mp (hmem t).1.le) (neg_le.mp ht.1)),
        le_min (hmem t).2.le ht.2⟩
    exact eqOn_solution_Icc hK hR ((hf (radius t)).1.trans (hf T).1.symm)
      (fun u hu ↦ ((hf (radius t)).2 u (hs _ hr hu)).mono (hs _ hr))
      (fun u hu ↦ ((hf T).2 u (hs _ hT hu)).mono (hs _ hT)) ht'
  have hg (t : ℝ) : HasDerivAt g (Z (g t)) t := by
    let T := radius t
    have hnhds := Icc_mem_nhds (hmem t).1 (hmem t).2
    have ht : t ∈ Icc (-↑T) ↑T := Ioo_subset_Icc_self (hmem t)
    rw [heq T ht]
    exact (((hf T).2 t ht).hasDerivAt hnhds).congr_of_eventuallyEq
      (Filter.mem_of_superset hnhds (heq T))
  refine ⟨g, ⟨(hf (radius 0)).1, hg⟩, fun j hj ↦ ?_⟩
  exact ODE_solution_unique_univ (v := fun _ ↦ Z) (s := fun _ ↦ univ)
    (fun _ ↦ hK.lipschitzOnWith) (fun t ↦ ⟨hj.2 t, mem_univ _⟩)
    (fun t ↦ ⟨hg t, mem_univ _⟩) (hj.1.trans (hf (radius 0)).1.symm)

/-- A compactly supported continuously differentiable vector field has exactly one
global trajectory through each initial point. -/
theorem existsUnique_global_solution_of_hasCompactSupport [FiniteDimensional ℝ E]
    {Z : E → E} (hZ : ContDiff ℝ 1 Z) (hcompact : HasCompactSupport Z) (x : E) :
    ∃! f : ℝ → E, f 0 = x ∧ ∀ t, HasDerivAt f (Z (f t)) t := by
  obtain ⟨K, hK⟩ := hZ.lipschitzWith_of_hasCompactSupport hcompact one_ne_zero
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuous hZ.continuous
  exact existsUnique_global_solution_of_lipschitzWith hK
    (M := ⟨max M 0, le_max_right _ _⟩) (fun y ↦ (hM y).trans (le_max_left _ _)) x

variable [FiniteDimensional ℝ E] {Z : E → E}
    (hZ : ContDiff ℝ 1 Z) (hcompact : HasCompactSupport Z)

/-- The complete flow of a compactly supported continuously differentiable vector field,
with time as the first argument and initial state as the second. -/
noncomputable def completeFlow (t : ℝ) (x : E) : E :=
  (existsUnique_global_solution_of_hasCompactSupport hZ hcompact x).exists.choose t

/-- The flow starts at the specified initial point. -/
@[simp] theorem completeFlow_zero (x : E) : completeFlow hZ hcompact 0 x = x :=
  (existsUnique_global_solution_of_hasCompactSupport hZ hcompact x).exists.choose_spec.1

/-- The time derivative of the flow equals the vector field at the current state. -/
theorem hasDerivAt_completeFlow (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ completeFlow hZ hcompact s x)
      (Z (completeFlow hZ hcompact t x)) t :=
  (existsUnique_global_solution_of_hasCompactSupport hZ hcompact x).exists.choose_spec.2 t

/-- At time zero the trajectory derivative is the vector field at its initial point. -/
theorem hasDerivAt_completeFlow_zero (x : E) :
    HasDerivAt (fun t ↦ completeFlow hZ hcompact t x) (Z x) 0 := by
  simpa only [completeFlow_zero] using hasDerivAt_completeFlow hZ hcompact 0 x

/-- A global trajectory with the same initial state agrees with the complete flow. -/
theorem eq_completeFlow {x : E} {f : ℝ → E} (h₀ : f 0 = x)
    (hf : ∀ t, HasDerivAt f (Z (f t)) t) :
    f = fun t ↦ completeFlow hZ hcompact t x :=
  (existsUnique_global_solution_of_hasCompactSupport hZ hcompact x).unique ⟨h₀, hf⟩
    ⟨completeFlow_zero hZ hcompact x, fun t ↦ hasDerivAt_completeFlow hZ hcompact t x⟩

/-- First flowing for time `s` and then for time `t` equals flowing for time `t + s`. -/
theorem completeFlow_add (t s : ℝ) (x : E) :
    completeFlow hZ hcompact (t + s) x =
      completeFlow hZ hcompact t (completeFlow hZ hcompact s x) := by
  have hderiv (u : ℝ) : HasDerivAt (fun v ↦ completeFlow hZ hcompact (v + s) x)
      (Z (completeFlow hZ hcompact (u + s) x)) u := by
    simpa only [Function.comp_def, id_eq, one_smul] using
      (hasDerivAt_completeFlow hZ hcompact (u + s) x).scomp u ((hasDerivAt_id u).add_const s)
  exact congrFun (eq_completeFlow hZ hcompact (by simp only [zero_add]) hderiv) t

/-- The flow at time `-t` inverts the flow at time `t`. -/
theorem completeFlow_neg_leftInverse (t : ℝ) :
    LeftInverse (completeFlow hZ hcompact (-t)) (completeFlow hZ hcompact t) := by
  intro x
  rw [← completeFlow_add, neg_add_cancel, completeFlow_zero]

/-- The complete flow is jointly continuous in time and initial state. -/
theorem continuous_completeFlow : Continuous (uncurry (completeFlow hZ hcompact)) := by
  obtain ⟨K, hK⟩ := hZ.lipschitzWith_of_hasCompactSupport hcompact one_ne_zero
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuous hZ.continuous
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t, x⟩
  let T := |t| + 1
  have hT : 0 < T := by dsimp [T]; linarith [abs_nonneg t]
  have hleft : -T < t := by dsimp [T]; linarith [neg_abs_le t]
  have hright : t < T := by dsimp [T]; linarith [le_abs_self t]
  obtain ⟨A, hA, hAc⟩ := exists_flow_on_Icc hK
    (M := ⟨max M 0, le_max_right _ _⟩) (fun y ↦ (hM y).trans (le_max_left _ _)) x hT
  have hnhds : closedBall x (1 : ℝ) ×ˢ Icc (-T) T ∈ 𝓝 (x, t) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (closedBall_mem_nhds x zero_lt_one) (Icc_mem_nhds hleft hright)
  have hmem : (x, t) ∈ closedBall x (1 : ℝ) ×ˢ Icc (-T) T :=
    mk_mem_prod (mem_closedBall_self zero_le_one) ⟨hleft.le, hright.le⟩
  have hAt : ContinuousAt A (x, t) :=
    (hAc (x, t) hmem).continuousAt hnhds
  have hswap : ContinuousAt (A ∘ (Prod.swap : ℝ × E → E × ℝ)) (t, x) :=
    hAt.comp (f := (Prod.swap : ℝ × E → E × ℝ)) continuous_swap.continuousAt
  refine hswap.congr_of_eventuallyEq ?_
  have hs : Icc (-T) T ×ˢ closedBall x (1 : ℝ) ∈ 𝓝 (t, x) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds hleft hright) (closedBall_mem_nhds x zero_lt_one)
  filter_upwards [hs] with p hp
  exact eqOn_solution_Icc hK hT ((completeFlow_zero hZ hcompact p.2).trans (hA p.2 hp.2).1.symm)
    (fun u _ ↦ (hasDerivAt_completeFlow hZ hcompact u p.2).hasDerivWithinAt)
    (hA p.2 hp.2).2 hp.1

/-- For a smooth vector field each trajectory is smooth in time. -/
theorem contDiff_time_completeFlow (hZsmooth : ContDiff ℝ ∞ Z) (x : E) :
    ContDiff ℝ ∞ (fun t ↦ completeFlow hZ hcompact t x) := by
  rw [contDiff_infty]
  intro n
  induction n with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
      fun t ↦ (hasDerivAt_completeFlow hZ hcompact t x).continuousAt)
  | succ n hn =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_completeFlow hZ hcompact t x).differentiableAt, by simp, ?_⟩
    have heq : deriv (fun t ↦ completeFlow hZ hcompact t x) =
        fun t ↦ Z (completeFlow hZ hcompact t x) :=
      funext fun t ↦ (hasDerivAt_completeFlow hZ hcompact t x).deriv
    rw [heq]
    exact (hZsmooth.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).comp hn

end NLW
