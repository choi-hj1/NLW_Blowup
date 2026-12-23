module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import NLW.Radial.Inward
import NLW.Radial.Nonautonomous
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith

/-! # Entire transverse curves

Strictly outward endpoint velocities give backward trapping. A nested family of compact
sets of initial states then gives a single trajectory that stays in the strip for all time.
-/

public section

open Function Set
open scoped NNReal Topology

namespace NLW

private theorem mem_Ioo_of_hasDerivAt_outward {u : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {K b : ℝ} (hu : ∀ t, HasDerivAt u (G t (u t)) t)
    (hzero : ∀ t, G t 0 < 0) (hK : ∀ t, 0 < G t K)
    (hb : u b ∈ Ioo 0 K) {t : ℝ} (ht : t ≤ b) : u t ∈ Ioo 0 K := by
  have hrev (s : ℝ) : HasDerivAt (fun r ↦ u (-r)) (-G (-s) (u (-s))) s := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (hu (-s)).comp s (hasDerivAt_neg s)
  have hstay := mem_Ioo_of_hasDerivAt_inward (f := fun s ↦ u (-s)) (a := -b)
    (fun s _ ↦ (hrev s).continuousAt.continuousWithinAt)
    (by simpa only [neg_neg] using hb)
    (fun s _ hs ↦ ⟨-G (-s) 0, neg_pos.mpr (hzero (-s)), by simpa only [hs] using hrev s⟩)
    (fun s _ hs ↦ ⟨-G (-s) K, neg_neg_of_pos (hK (-s)), by simpa only [hs] using hrev s⟩)
    (-t) (neg_le_neg ht)
  simpa only [neg_neg] using hstay

/-- A continuous scalar field on the strip `ℝ × [0, K]` with a uniform state Lipschitz
constant and strictly outward endpoint velocities has an entire continuously differentiable
integral curve in `(0, K)`. The endpoint signs and Lipschitz bound control the size of the
field on the strip. -/
theorem exists_entire_transverse_curve {F : ℝ → ℝ → ℝ} {K : ℝ} {L : ℝ≥0}
    (hK : 0 < K) (hcont : ContinuousOn (uncurry F) (univ ×ˢ Icc 0 K))
    (hlip : ∀ a, LipschitzOnWith L (F a) (Icc 0 K))
    (hzero : ∀ a, F a 0 < 0) (hupper : ∀ a, 0 < F a K) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ 1 κ ∧ ∀ a, κ a ∈ Ioo 0 K ∧ HasDerivAt κ (F a (κ a)) a := by
  classical
  let clamp (x : ℝ) := max 0 (min K x)
  let G (a x : ℝ) := F a (clamp x)
  have hmem (x : ℝ) : clamp x ∈ Icc 0 K :=
    ⟨le_max_left _ _, max_le hK.le (min_le_left _ _)⟩
  have hclamp (x : ℝ) (hx : x ∈ Icc 0 K) : clamp x = x := by
    simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
  have hG_eq (a x : ℝ) (hx : x ∈ Icc 0 K) : G a x = F a x :=
    congrArg (F a) (hclamp x hx)
  have hGzero (a : ℝ) : G a 0 < 0 :=
    (hG_eq a 0 ⟨le_rfl, hK.le⟩).trans_lt (hzero a)
  have hGupper (a : ℝ) : 0 < G a K :=
    (hupper a).trans_eq (hG_eq a K ⟨hK.le, le_rfl⟩).symm
  have hGcont : Continuous (uncurry G) :=
    hcont.comp_continuous
      (continuous_fst.prodMk ((continuous_const.max (continuous_const.min continuous_id)).comp
        continuous_snd)) (fun p ↦ ⟨mem_univ _, hmem p.2⟩)
  have hclampLip : LipschitzWith 1 clamp :=
    (LipschitzWith.id.const_min K).const_max 0
  have hGlip (a : ℝ) : LipschitzWith L (G a) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    calc
      dist (G a x) (G a y) ≤ (L : ℝ) * dist (clamp x) (clamp y) :=
        (hlip a).dist_le_mul _ (hmem x) _ (hmem y)
      _ ≤ (L : ℝ) * dist x y :=
        mul_le_mul_of_nonneg_left (by simpa only [NNReal.coe_one, one_mul] using
          (hclampLip.dist_le_mul x y)) L.coe_nonneg
  -- The two endpoint signs give a two-sided bound from the same Lipschitz constant.
  have hbound (a x : ℝ) (hx : x ∈ Icc 0 K) : ‖F a x‖ ≤ (L : ℝ) * K := by
    have hlo := (hlip a).dist_le_mul _ (show K ∈ Icc 0 K from ⟨hK.le, le_rfl⟩) _ hx
    have hhi := (hlip a).dist_le_mul _ hx _ (show 0 ∈ Icc 0 K from ⟨le_rfl, hK.le⟩)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)] at hlo
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hx.1] at hhi
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have hwidth := mul_le_mul_of_nonneg_left
        (show K - x ≤ K by linarith only [hx.1]) L.coe_nonneg
      linarith only [le_abs_self (F a K - F a x), hlo, hwidth, hupper a]
    · have hwidth := mul_le_mul_of_nonneg_left hx.2 L.coe_nonneg
      linarith only [le_abs_self (F a x - F a 0), hhi, hwidth, hzero a]
  let M : ℝ≥0 := ⟨(L : ℝ) * K, mul_nonneg L.coe_nonneg hK.le⟩
  have hsolution (b x : ℝ) :
      ∃ u : ℝ → ℝ, u b = x ∧ ∀ t, HasDerivAt u (G t (u t)) t :=
    exists_global_time_dependent_ode (L := M) hGlip
      (fun y ↦ hGcont.comp (continuous_id.prodMk continuous_const))
      (fun a y ↦ hbound a (clamp y) (hmem y)) b x
  choose u hu0 hu using hsolution 0
  have hcontinuous (x : ℝ) : Continuous (u x) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hu x t).continuousAt
  have hdepend (t : ℝ) (ht : 0 ≤ t) : Continuous (fun x ↦ u x t) := by
    refine (LipschitzWith.of_dist_le_mul (K :=
      (⟨Real.exp ((L : ℝ) * t), (Real.exp_pos _).le⟩ : ℝ≥0)) fun x y ↦ ?_).continuous
    have h := dist_le_of_trajectories_ODE hGlip
      (hcontinuous x).continuousOn (fun s _ ↦ (hu x s).hasDerivWithinAt)
      (hcontinuous y).continuousOn (fun s _ ↦ (hu y s).hasDerivWithinAt)
      (show dist (u x 0) (u y 0) ≤ dist x y by rw [hu0 x, hu0 y])
      t (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
    change dist (u x t) (u y t) ≤ Real.exp ((L : ℝ) * t) * dist x y
    simpa only [sub_zero, mul_comm (dist x y)] using h
  -- Each horizon gives a closed set of initial states that survive up to that time.
  let S (n : ℕ) := ⋂ t : Icc (0 : ℝ) n, (fun x ↦ u x t) ⁻¹' Icc 0 K
  have hclosed (n : ℕ) : IsClosed (S n) :=
    isClosed_iInter fun t ↦ isClosed_Icc.preimage (hdepend t t.property.1)
  have hcompact : IsCompact (S 0) := by
    refine (isCompact_Icc (a := (0 : ℝ)) (b := K)).of_isClosed_subset (hclosed 0) ?_
    intro x hx
    have hx0 := mem_iInter.mp hx ⟨0, by simp⟩
    change u x 0 ∈ Icc 0 K at hx0
    rwa [hu0 x] at hx0
  have hnested (n : ℕ) : S (n + 1) ⊆ S n := by
    intro x hx
    exact mem_iInter.mpr fun t ↦ mem_iInter.mp hx
      ⟨t, t.property.1, t.property.2.trans (Nat.cast_le.mpr (Nat.le_succ n))⟩
  have hnonempty (n : ℕ) : (S n).Nonempty := by
    -- Start at the midpoint at time n and integrate backward.
    obtain ⟨v, hvn, hv⟩ := hsolution n (K / 2)
    have hvn' : v n ∈ Ioo 0 K := by
      rw [hvn]
      exact ⟨by linarith only [hK], by linarith only [hK]⟩
    have heq : u (v 0) = v :=
      ODE_solution_unique_univ (s := fun _ ↦ univ)
        (fun a ↦ (hGlip a).lipschitzOnWith)
        (fun a ↦ ⟨hu (v 0) a, mem_univ _⟩) (fun a ↦ ⟨hv a, mem_univ _⟩)
        (hu0 (v 0))
    refine ⟨v 0, mem_iInter.mpr fun t ↦ ?_⟩
    change u (v 0) t ∈ Icc 0 K
    rw [heq]
    exact Ioo_subset_Icc_self (mem_Ioo_of_hasDerivAt_outward hv hGzero hGupper hvn' t.property.2)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    S hnested hnonempty hcompact hclosed
  have hforward (t : ℝ) (ht : 0 ≤ t) : u x t ∈ Icc 0 K := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact mem_iInter.mp (mem_iInter.mp hx n) ⟨t, ht, hn⟩
  -- A positive-time contact would be a local extremum with nonzero derivative.
  have hinterior (t : ℝ) (ht : 0 < t) : u x t ∈ Ioo 0 K := by
    have hnear : ∀ᶠ s in 𝓝 t, u x s ∈ Icc 0 K := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hforward s (le_of_lt hs)
    have hm := hforward t ht.le
    constructor
    · refine lt_of_le_of_ne hm.1 fun heq ↦ ?_
      have hlo : IsLocalMin (u x) t := hnear.mono fun s hs ↦ heq ▸ hs.1
      have hd := hlo.deriv_eq_zero
      rw [(hu x t).deriv, ← heq] at hd
      exact (hGzero t).ne hd
    · refine lt_of_le_of_ne hm.2 fun heq ↦ ?_
      have hhi : IsLocalMax (u x) t := hnear.mono fun s hs ↦ heq.symm ▸ hs.2
      have hd := hhi.deriv_eq_zero
      rw [(hu x t).deriv, heq] at hd
      exact (hGupper t).ne' hd
  have hstay (t : ℝ) : u x t ∈ Ioo 0 K := by
    by_cases ht : 0 < t
    · exact hinterior t ht
    · exact mem_Ioo_of_hasDerivAt_outward (hu x) hGzero hGupper
        (hinterior 1 zero_lt_one) ((le_of_not_gt ht).trans zero_le_one)
  have hderiv (a : ℝ) : HasDerivAt (u x) (F a (u x a)) a :=
    (hu x a).congr_deriv (hG_eq a (u x a) (Ioo_subset_Icc_self (hstay a)))
  refine ⟨u x, contDiff_one_iff_deriv.mpr ⟨fun a ↦ (hu x a).differentiableAt, ?_⟩,
    fun a ↦ ⟨hstay a, hderiv a⟩⟩
  have heq : deriv (u x) = fun a ↦ G a (u x a) := funext fun a ↦ (hu x a).deriv
  rw [heq]
  exact hGcont.comp (continuous_id.prodMk (hcontinuous x))

end NLW
