module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.NNNorm

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Affine linear evolution on a real Banach space

On each bounded time interval, radial clipping gives a bounded Lipschitz vector field.
A two-sided Grönwall bound keeps its solution inside the clipping radius.
Uniqueness on overlaps then gives a global trajectory.
-/

public section

namespace NLW

open Set
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def radialClip (R : ℝ) (x : E) : E :=
  (R / max R ‖x‖) • x

private theorem radialClip_eq_self {R : ℝ} (hR : 0 < R) {x : E} (hx : ‖x‖ ≤ R) :
    radialClip R x = x := by
  rw [radialClip, max_eq_left hx, div_self hR.ne', one_smul]

private theorem norm_radialClip_le {R : ℝ} (hR : 0 < R) (x : E) :
    ‖radialClip R x‖ ≤ min R ‖x‖ := by
  have hp : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
  rw [radialClip, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hp.le)]
  apply le_min
  · rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le
  · calc
      (R / max R ‖x‖) * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right ((div_le_one hp).2 (le_max_left _ _)) (norm_nonneg _)
      _ = ‖x‖ := one_mul _

private theorem lipschitzWith_radialClip {R : ℝ} (hR : 0 < R) :
    LipschitzWith 2 (radialClip (E := E) R) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  let d : E → ℝ := fun z => max R ‖z‖
  have hd (z : E) : 0 < d z := hR.trans_le (le_max_left _ _)
  have hcoef : R / d x ≤ 1 := (div_le_one (hd x)).2 (le_max_left _ _)
  have hden : |d x - d y| ≤ ‖x - y‖ := by
    have hmax : LipschitzWith 1 (fun z : ℝ => max R z) := LipschitzWith.id.const_max R
    have h := hmax.dist_le_mul ‖x‖ ‖y‖
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact h.trans (abs_norm_sub_norm_le x y)
  have hsplit : radialClip R x - radialClip R y =
      (R / d x) • (x - y) - ((d x - d y) / d x) • radialClip R y := by
    change (R / d x) • x - (R / d y) • y =
      (R / d x) • (x - y) - ((d x - d y) / d x) • ((R / d y) • y)
    rw [smul_sub, smul_smul, sub_sub, ← add_smul]
    congr 2
    field_simp [(hd x).ne', (hd y).ne']
    ring
  rw [hsplit, NNReal.coe_ofNat]
  calc
    ‖(R / d x) • (x - y) - ((d x - d y) / d x) • radialClip R y‖
        ≤ ‖(R / d x) • (x - y)‖ + ‖((d x - d y) / d x) • radialClip R y‖ :=
      norm_sub_le _ _
    _ ≤ ‖x - y‖ + ‖x - y‖ := by
      apply add_le_add
      · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le (hd x).le)]
        exact mul_le_of_le_one_left (norm_nonneg _) hcoef
      · rw [norm_smul, norm_div, Real.norm_of_nonneg (hd x).le]
        calc
          (‖d x - d y‖ / d x) * ‖radialClip R y‖ ≤
              (‖d x - d y‖ / d x) * d x :=
            mul_le_mul_of_nonneg_left
              (((norm_radialClip_le hR y).trans (min_le_left _ _)).trans (le_max_left _ _))
              (div_nonneg (norm_nonneg _) (hd x).le)
          _ = |d x - d y| := by rw [div_mul_cancel₀ _ (hd x).ne', Real.norm_eq_abs]
          _ ≤ ‖x - y‖ := hden
    _ = 2 * ‖x - y‖ := (two_mul _).symm

private theorem affine_lipschitzWith {A : E →L[ℝ] E} {b : E} {K : ℝ≥0}
    (hA : ‖A‖ ≤ (K : ℝ)) : LipschitzWith K (fun x => A x + b) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  rw [add_sub_add_right_eq_sub, ← map_sub]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- Two solutions of the same affine linear equation on an open bounded interval
agree throughout that interval if they agree at one interior time. -/
theorem eqOn_of_hasDerivAt_affine_ode {L : ℝ → E →L[ℝ] E} {g u v : ℝ → E}
    {l r a : ℝ} (hL : ContinuousOn L (Icc l r)) (ha : a ∈ Ioo l r)
    (hu : ∀ t ∈ Ioo l r, HasDerivAt u (L t (u t) + g t) t)
    (hv : ∀ t ∈ Ioo l r, HasDerivAt v (L t (v t) + g t) t) (h₀ : u a = v a) :
    EqOn u v (Ioo l r) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  let Kbound : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  refine ODE_solution_unique_of_mem_Ioo (K := Kbound) (v := fun t x => L t x + g t)
    (s := fun _ => univ) (fun t ht => ?_) ha
    (fun t ht => ⟨hu t ht, mem_univ _⟩) (fun t ht => ⟨hv t ht, mem_univ _⟩) h₀
  exact (affine_lipschitzWith (K := Kbound) ((hK t (Ioo_subset_Icc_self ht)).trans
    (le_max_left K 0))).lipschitzOnWith

/-- Two solutions with derivatives within a closed bounded interval agree there if they
agree at any point of the interval, including either endpoint. -/
theorem eqOn_of_hasDerivWithinAt_affine_ode {L : ℝ → E →L[ℝ] E} {g u v : ℝ → E}
    {l r a : ℝ} (hL : ContinuousOn L (Icc l r)) (ha : a ∈ Icc l r)
    (hu : ∀ t ∈ Icc l r, HasDerivWithinAt u (L t (u t) + g t) (Icc l r) t)
    (hv : ∀ t ∈ Icc l r, HasDerivWithinAt v (L t (v t) + g t) (Icc l r) t)
    (h₀ : u a = v a) : EqOn u v (Icc l r) := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  let Kbound : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  have hLip (t : ℝ) (ht : t ∈ Icc l r) :
      LipschitzOnWith Kbound (fun x => L t x + g t) univ :=
    (affine_lipschitzWith (K := Kbound) ((hK t ht).trans (le_max_left K 0))).lipschitzOnWith
  have huc : ContinuousOn u (Icc l r) := fun t ht => (hu t ht).continuousWithinAt
  have hvc : ContinuousOn v (Icc l r) := fun t ht => (hv t ht).continuousWithinAt
  rw [← Icc_union_Icc_eq_Icc ha.1 ha.2]
  apply EqOn.union
  · have hsub : Icc l a ⊆ Icc l r := Icc_subset_Icc_right ha.2
    have hmem (t : ℝ) (ht : t ∈ Ioc l a) : t ∈ Ioc l r := ⟨ht.1, ht.2.trans ha.2⟩
    exact ODE_solution_unique_of_mem_Icc_left (v := fun t x => L t x + g t)
      (fun t ht => hLip t (hsub (Ioc_subset_Icc_self ht)))
      (huc.mono hsub)
      (fun t ht => (hu t (Ioc_subset_Icc_self (hmem t ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem (hmem t ht))) (fun _ _ => mem_univ _)
      (hvc.mono hsub)
      (fun t ht => (hv t (Ioc_subset_Icc_self (hmem t ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem (hmem t ht))) (fun _ _ => mem_univ _) h₀
  · have hsub : Icc a r ⊆ Icc l r := Icc_subset_Icc_left ha.1
    have hmem (t : ℝ) (ht : t ∈ Ico a r) : t ∈ Ico l r := ⟨ha.1.trans ht.1, ht.2⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun t x => L t x + g t)
      (fun t ht => hLip t (hsub (Ico_subset_Icc_self ht)))
      (huc.mono hsub)
      (fun t ht => (hu t (Ico_subset_Icc_self (hmem t ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (hmem t ht))) (fun _ _ => mem_univ _)
      (hvc.mono hsub)
      (fun t ht => (hv t (Ico_subset_Icc_self (hmem t ht))).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem (hmem t ht))) (fun _ _ => mem_univ _) h₀

private theorem norm_le_gronwall_of_hasDerivAt {u w : ℝ → E} {a t K G : ℝ}
    (hat : a ≤ t) (hu : ∀ s ∈ Icc a t, HasDerivAt u (w s) s)
    (hw : ∀ s ∈ Icc a t, ‖w s‖ ≤ K * ‖u s‖ + G) :
    ‖u t‖ ≤ gronwallBound ‖u a‖ K G (t - a) :=
  norm_le_gronwallBound_of_norm_deriv_right_le (HasDerivAt.continuousOn hu)
    (fun s hs => (hu s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    le_rfl (fun s hs => hw s (Ico_subset_Icc_self hs)) t ⟨hat, le_rfl⟩

/-- An affine linear equation with coefficients continuous on a closed bounded interval
has a solution on its interior through any prescribed interior initial condition. -/
theorem exists_hasDerivAt_affine_ode_on_Ioo [CompleteSpace E]
    {L : ℝ → E →L[ℝ] E} {g : ℝ → E} {l r a : ℝ}
    (hL : ContinuousOn L (Icc l r)) (hg : ContinuousOn g (Icc l r))
    (ha : a ∈ Ioo l r) (x₀ : E) :
    ∃ u : ℝ → E, u a = x₀ ∧ ∀ t ∈ Ioo l r, HasDerivAt u (L t (u t) + g t) t := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let Kbound : ℝ≥0 := ⟨max K 0, le_max_right _ _⟩
  let Gbound : ℝ≥0 := ⟨max G 0, le_max_right _ _⟩
  let T : ℝ≥0 := ⟨max (r - a) (a - l), (sub_pos.mpr ha.2).le.trans (le_max_left _ _)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := (T : ℝ))).exists_bound_of_continuousOn
    (f := gronwallBound ‖x₀‖ Kbound Gbound)
    (fun s _ => (hasDerivAt_gronwallBound ‖x₀‖ Kbound Gbound s).continuousAt.continuousWithinAt)
  let R : ℝ≥0 := ⟨max M 0 + 1, (add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one).le⟩
  have hR : 0 < (R : ℝ) := add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
  let F (t : ℝ) (x : E) := L t (radialClip R x) + g t
  have hF_bound {t : ℝ} (ht : t ∈ Icc l r) (x : E) :
      ‖F t x‖ ≤ (Kbound : ℝ) * min (R : ℝ) ‖x‖ + Gbound := by
    have hKt : ‖L t‖ ≤ (Kbound : ℝ) := (hK t ht).trans (le_max_left _ _)
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hG t ht).trans (le_max_left _ _)))
    refine ((L t).le_opNorm _).trans ?_
    exact mul_le_mul hKt (norm_radialClip_le hR x) (norm_nonneg _) Kbound.coe_nonneg
  let B := Kbound * R + Gbound
  let a' : Icc l r := ⟨a, Ioo_subset_Icc_self ha⟩
  have hp : IsPicardLindelof F a' x₀ (B * T) 0 B (Kbound * 2) := by
    refine ⟨fun t ht => ?_, fun x _ => ?_, fun t ht x _ => ?_, ?_⟩
    · have hKt : ‖L t‖ ≤ (Kbound : ℝ) := (hK t ht).trans (le_max_left _ _)
      exact ((affine_lipschitzWith (b := g t) hKt).comp
        (lipschitzWith_radialClip hR)).lipschitzOnWith
    · exact (((LipschitzWith.continuous (ContinuousLinearMap.lipschitzWith_apply
        (radialClip R x))).comp_continuousOn hL).add hg)
    · exact (hF_bound ht x).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (min_le_left _ _) Kbound.coe_nonneg) _)
    · change (B : ℝ) * (T : ℝ) ≤ ((B * T : ℝ≥0) : ℝ) - 0
      rw [sub_zero, NNReal.coe_mul]
  obtain ⟨u, hu₀, hu⟩ := hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hu' (t : ℝ) (ht : t ∈ Ioo l r) : HasDerivAt u (F t (u t)) t :=
    (hu t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hw (t : ℝ) (ht : t ∈ Ioo l r) :
      ‖F t (u t)‖ ≤ (Kbound : ℝ) * ‖u t‖ + Gbound :=
    (hF_bound (Ioo_subset_Icc_self ht) _).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) Kbound.coe_nonneg) _)
  refine ⟨u, hu₀, fun t ht => (hu' t ht).congr_deriv ?_⟩
  have hbound : ‖u t‖ ≤ gronwallBound ‖x₀‖ Kbound Gbound |t - a| := by
    rcases le_total a t with hat | hta
    · have hsub : Icc a t ⊆ Ioo l r := fun s hs =>
        ⟨ha.1.trans_le hs.1, hs.2.trans_lt ht.2⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hat), ← hu₀]
      exact norm_le_gronwall_of_hasDerivAt hat (fun s hs => hu' s (hsub hs))
        (fun s hs => hw s (hsub hs))
    · have hsub (s : ℝ) (hs : s ∈ Icc (-a) (-t)) : -s ∈ Ioo l r :=
        ⟨ht.1.trans_le (le_neg.mp hs.2), (neg_le.mp hs.1).trans_lt ha.2⟩
      have hrev (s : ℝ) (hs : s ∈ Icc (-a) (-t)) :
          HasDerivAt (fun z => u (-z)) (-F (-s) (u (-s))) s := by
        simpa only [neg_one_smul, Function.comp_apply, Function.comp_def] using
          (hu' (-s) (hsub s hs)).scomp s (hasDerivAt_neg s)
      have hb := norm_le_gronwall_of_hasDerivAt (neg_le_neg hta) hrev
        (fun s hs => by simpa only [norm_neg] using hw (-s) (hsub s hs))
      have hu₀' : u a = x₀ := hu₀
      simp only [neg_neg, neg_sub_neg, hu₀'] at hb
      rw [abs_of_nonpos (sub_nonpos.mpr hta), neg_sub]
      exact hb
  have hdist : |t - a| ∈ Icc 0 (T : ℝ) := by
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
    · have h : a - l ≤ (T : ℝ) := le_max_right _ _
      linarith only [h, ht.1]
    · exact (sub_le_sub_right ht.2.le a).trans (le_max_left _ _)
  have hscalar : gronwallBound ‖x₀‖ Kbound Gbound |t - a| ≤ M := by
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hM _ hdist)
  have hle : ‖u t‖ ≤ (R : ℝ) := hbound.trans <|
    hscalar.trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
  change L t (radialClip R (u t)) + g t = L t (u t) + g t
  rw [radialClip_eq_self hR hle]

/-- Continuous affine linear evolution on a real Banach space has a unique global solution
through any prescribed initial time and state. -/
theorem existsUnique_global_affine_ode [CompleteSpace E]
    {L : ℝ → E →L[ℝ] E} {g : ℝ → E} (hL : Continuous L) (hg : Continuous g)
    (a : ℝ) (x₀ : E) :
    ∃! u : ℝ → E, u a = x₀ ∧ ∀ t, HasDerivAt u (L t (u t) + g t) t := by
  classical
  have ha (R : Ioi (0 : ℝ)) : a ∈ Ioo (a - (R : ℝ)) (a + (R : ℝ)) :=
    ⟨sub_lt_self _ R.property, lt_add_of_pos_right _ R.property⟩
  have hex (R : Ioi (0 : ℝ)) := exists_hasDerivAt_affine_ode_on_Ioo
    hL.continuousOn hg.continuousOn (ha R) x₀
  choose u hu₀ hu using hex
  have hagree (R S : Ioi (0 : ℝ)) :
      EqOn (u R) (u S)
        (Ioo (a - (R : ℝ)) (a + (R : ℝ)) ∩ Ioo (a - (S : ℝ)) (a + (S : ℝ))) := by
    rw [Ioo_inter_Ioo]
    refine eqOn_of_hasDerivAt_affine_ode (g := g) hL.continuousOn ?_ ?_ ?_
      ((hu₀ R).trans (hu₀ S).symm)
    · rw [← Ioo_inter_Ioo]
      exact ⟨ha R, ha S⟩
    · intro t ht
      rw [← Ioo_inter_Ioo] at ht
      exact hu R t ht.1
    · intro t ht
      rw [← Ioo_inter_Ioo] at ht
      exact hu S t ht.2
  let R (t : ℝ) : Ioi (0 : ℝ) := ⟨|t - a| + 1, add_pos_of_nonneg_of_pos
    (abs_nonneg _) zero_lt_one⟩
  have hmem (t : ℝ) : t ∈ Ioo (a - (R t : ℝ)) (a + (R t : ℝ)) := by
    have h := abs_lt.mp (lt_add_of_pos_right |t - a| zero_lt_one)
    change a - (|t - a| + 1) < t ∧ t < a + (|t - a| + 1)
    constructor
    · linarith only [h.1]
    · linarith only [h.2]
  let U (t : ℝ) := u (R t) t
  have hU (t : ℝ) : HasDerivAt U (L t (U t) + g t) t := by
    have heq : U =ᶠ[𝓝 t] u (R t) := by
      filter_upwards [Ioo_mem_nhds (hmem t).1 (hmem t).2] with s hs
      exact hagree (R s) (R t) ⟨hmem s, hs⟩
    exact ((hu (R t) t (hmem t)).congr_of_eventuallyEq heq).congr_deriv
      (congrArg (fun x => L t x + g t) heq.eq_of_nhds.symm)
  refine ⟨U, ⟨hu₀ (R a), hU⟩, fun v ⟨hv₀, hv⟩ => ?_⟩
  funext t
  exact eqOn_of_hasDerivAt_affine_ode hL.continuousOn (ha (R t))
    (fun s _ => hv s) (fun s _ => hU s) (hv₀.trans (hu₀ (R a)).symm) (hmem t)

/-- Continuous coefficients on a closed bounded interval give a solution through any point
of the interval, including either endpoint. The solution has the stated derivative at every
point of the interval as a function on the real line. -/
theorem exists_hasDerivAt_affine_ode_on_Icc [CompleteSpace E]
    {L : ℝ → E →L[ℝ] E} {g : ℝ → E} {l r a : ℝ}
    (hL : ContinuousOn L (Icc l r)) (hg : ContinuousOn g (Icc l r))
    (ha : a ∈ Icc l r) (x₀ : E) :
    ∃ u : ℝ → E, u a = x₀ ∧ ∀ t ∈ Icc l r, HasDerivAt u (L t (u t) + g t) t := by
  let hlr := ha.1.trans ha.2
  have hLc : Continuous (IccExtend hlr (fun t : Icc l r => L t)) :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hL)
  have hgc : Continuous (IccExtend hlr (fun t : Icc l r => g t)) :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hg)
  obtain ⟨u, ⟨hu₀, hu⟩, _⟩ := existsUnique_global_affine_ode hLc hgc a x₀
  exact ⟨u, hu₀, fun t ht => by simpa only [IccExtend_of_mem hlr _ ht] using hu t⟩

end NLW
