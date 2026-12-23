module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Smooth cutoffs for finitely many unoriented axes -/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

local notation "V" => EuclideanSpace ℝ (Fin 3)

private noncomputable def unitDirection (x : V) : V := ‖x‖⁻¹ • x

private theorem unitDirection_neg (x : V) : unitDirection (-x) = -unitDirection x := by
  simp [unitDirection, smul_neg]

private theorem unitDirection_smul {t : ℝ} (ht : 0 < t) (x : V) :
    unitDirection (t • x) = unitDirection x := by
  simp [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos ht, smul_smul, ht.ne']

private theorem norm_smul_unitDirection {x : V} (hx : x ≠ 0) :
    ‖x‖ • unitDirection x = x := by
  simp [unitDirection, smul_smul, norm_ne_zero_iff.mpr hx]

private theorem norm_chord {x : V} (hx : x ≠ 0) (u : V) :
    ‖x - ‖x‖ • u‖ = ‖x‖ * dist (unitDirection x) u := by
  rw [dist_eq_norm, ← norm_smul_of_nonneg (norm_nonneg x), smul_sub,
    norm_smul_unitDirection hx]

private theorem dist_neg_neg_axis (v w : V) : dist (-v) (-w) = dist v w := by
  rw [dist_eq_norm, dist_eq_norm, neg_sub_neg, norm_sub_rev]

private theorem dist_neg_left_axis (v w : V) : dist (-v) w = dist v (-w) := by
  rw [← dist_neg_neg_axis v (-w), neg_neg]

/-- The open double cone of chord radius `a` about the directions `u` and `-u`.
Its defining inequalities omit the vertex. -/
@[expose] def axisCone (u : V) (a : ℝ) : Set V :=
  {x | ‖x - ‖x‖ • u‖ < a * ‖x‖ ∨ ‖x - ‖x‖ • (-u)‖ < a * ‖x‖}

private theorem mem_axisCone_iff_chord {x u : V} {a : ℝ} (hx : x ≠ 0) :
    x ∈ axisCone u a ↔ dist (unitDirection x) u < a ∨ dist (unitDirection x) (-u) < a := by
  have hx' := norm_pos_iff.mpr hx
  change (_ < _ ∨ _ < _) ↔ _
  rw [norm_chord hx, norm_chord hx, mul_comm a ‖x‖,
    mul_lt_mul_iff_of_pos_left hx', mul_lt_mul_iff_of_pos_left hx']

/-- The chord inequalities defining an axis cone give an open subset of frequency space. -/
theorem isOpen_axisCone (u : V) (a : ℝ) : IsOpen (axisCone u a) :=
  (isOpen_lt (continuous_id.sub (continuous_norm.smul continuous_const)).norm
    (continuous_const.mul continuous_norm)).union
  (isOpen_lt (continuous_id.sub (continuous_norm.smul continuous_const)).norm
    (continuous_const.mul continuous_norm))

/-- Each cone contains the entire punctured line through its unit axis. -/
theorem smul_mem_axisCone {u : V} (hu : ‖u‖ = 1) {a t : ℝ} (ha : 0 < a) (ht : t ≠ 0) :
    t • u ∈ axisCone u a := by
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  rw [mem_axisCone_iff_chord (smul_ne_zero ht hu0)]
  have hunit : unitDirection u = u := by simp [unitDirection, hu]
  rcases lt_or_gt_of_ne ht with ht' | ht'
  · have heq : t • u = -((-t) • u) := by simp
    rw [heq, unitDirection_neg, unitDirection_smul (neg_pos.mpr ht'), hunit, dist_self]
    exact Or.inr ha
  · rw [unitDirection_smul ht', hunit, dist_self]
    exact Or.inl ha

/-- Membership in the open double cone is invariant under positive dilation. -/
theorem smul_mem_axisCone_iff {u x : V} {a t : ℝ} (ht : 0 < t) :
    t • x ∈ axisCone u a ↔ x ∈ axisCone u a := by
  by_cases hx : x = 0
  · simp [hx]
  rw [mem_axisCone_iff_chord (smul_ne_zero ht.ne' hx), mem_axisCone_iff_chord hx,
    unitDirection_smul ht]

/-- Each double cone is invariant under reversal of the frequency vector. -/
theorem neg_mem_axisCone_iff {u x : V} {a : ℝ} : -x ∈ axisCone u a ↔ x ∈ axisCone u a := by
  by_cases hx : x = 0
  · simp [hx]
  rw [mem_axisCone_iff_chord (neg_ne_zero.mpr hx), mem_axisCone_iff_chord hx,
    unitDirection_neg, dist_neg_left_axis, dist_neg_left_axis, neg_neg, or_comm]

private noncomputable def capCutoff (a : ℝ) (u x : V) : ℝ :=
  Real.smoothTransition (2 - 2 * dist (unitDirection x) u ^ 2 / a ^ 2)

private theorem capCutoff_eq_one {a : ℝ} (ha : 0 < a) {u x : V}
    (h : dist (unitDirection x) u < a / 2) : capCutoff a u x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hn : 0 ≤ dist (unitDirection x) u := dist_nonneg
  have hsq := pow_le_pow_left₀ hn h.le 2
  have ha2 : 0 < a ^ 2 := pow_pos ha 2
  have hd : 2 * dist (unitDirection x) u ^ 2 / a ^ 2 ≤ 1 := by
    apply (div_le_iff₀ ha2).2
    nlinarith only [hsq, ha2]
  linarith only [hd]

private theorem capCutoff_eq_zero {a : ℝ} (ha : 0 < a) {u x : V}
    (h : a ≤ dist (unitDirection x) u) : capCutoff a u x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq := pow_le_pow_left₀ ha.le h 2
  have hd : 2 ≤ 2 * dist (unitDirection x) u ^ 2 / a ^ 2 := by
    apply (le_div_iff₀ (pow_pos ha 2)).2
    linarith only [hsq]
  linarith only [hd]

private noncomputable def coneCutoff (R a : ℝ) (u x : V) : ℝ :=
  1 - Real.smoothTransition ((‖x‖ - R / 4) / (R / 4)) *
    ((1 - capCutoff a u x) * (1 - capCutoff a (-u) x))

private theorem coneCutoff_eq_one_of_norm_le {R a : ℝ} (hR : 0 < R) {u x : V}
    (hx : ‖x‖ ≤ R / 4) : coneCutoff R a u x = 1 := by
  unfold coneCutoff
  rw [Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith only [hR])),
    zero_mul, sub_zero]

private theorem radial_transition_eq_one {R : ℝ} (hR : 0 < R) {x : V}
    (hx : R / 2 ≤ ‖x‖) : Real.smoothTransition ((‖x‖ - R / 4) / (R / 4)) = 1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (by linarith only [hR])).2
  linarith only [hx]

private theorem contDiffAt_capCutoff {a : ℝ} {u x : V} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (capCutoff a u) x := by
  have hd : ContDiffAt ℝ ∞ (unitDirection : V → V) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  have hs : ContDiffAt ℝ ∞ (fun y => dist (unitDirection y) u ^ 2) x := by
    simp only [dist_eq_norm]
    exact (hd.sub contDiffAt_const).norm_sq ℝ
  exact Real.smoothTransition.contDiffAt.comp x
    (contDiffAt_const.sub ((contDiffAt_const.mul hs).div_const _))

private theorem contDiff_coneCutoff {R a : ℝ} (hR : 0 < R) (u : V) :
    ContDiff ℝ ∞ (coneCutoff R a u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    have hnear : ∀ᶠ y : V in 𝓝 0, ‖y‖ < R / 4 :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by
        change ‖(0 : V)‖ < R / 4
        rw [norm_zero]
        linarith only [hR])
    exact hnear.mono (fun _ hy => coneCutoff_eq_one_of_norm_le hR hy.le)
  · have hrad : ContDiffAt ℝ ∞ (fun y : V =>
        Real.smoothTransition ((‖y‖ - R / 4) / (R / 4))) x :=
      Real.smoothTransition.contDiffAt.comp x
        (((contDiffAt_norm ℝ hx).sub contDiffAt_const).div_const _)
    exact contDiffAt_const.sub (hrad.mul
      ((contDiffAt_const.sub (contDiffAt_capCutoff hx)).mul
        (contDiffAt_const.sub (contDiffAt_capCutoff hx))))

private theorem capCutoff_neg (a : ℝ) (u x : V) :
    capCutoff a u (-x) = capCutoff a (-u) x := by
  unfold capCutoff
  rw [unitDirection_neg, dist_neg_left_axis]

private theorem coneCutoff_even (R a : ℝ) (u : V) : Function.Even (coneCutoff R a u) := by
  intro x
  simp only [coneCutoff, norm_neg, capCutoff_neg, neg_neg]
  rw [mul_comm (1 - capCutoff a (-u) x)]

private theorem coneCutoff_mem_Icc (R a : ℝ) (u x : V) :
    coneCutoff R a u x ∈ Icc (0 : ℝ) 1 := by
  have hr (z : ℝ) : Real.smoothTransition z ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg z, Real.smoothTransition.le_one z⟩
  have hc (v : V) : 1 - capCutoff a v x ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hm {b c : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hc' : c ∈ Icc (0 : ℝ) 1) :
      b * c ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hb.1 hc'.1, (mul_le_of_le_one_left hc'.1 hb.2).trans hc'.2⟩
  have h := hm (hr ((‖x‖ - R / 4) / (R / 4))) (hm (hc u) (hc (-u)))
  exact ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩

private theorem coneCutoff_eq_one_of_mem_axisCone {R a : ℝ} (ha : 0 < a) {u x : V}
    (hx : x ∈ axisCone u (a / 2)) : coneCutoff R a u x = 1 := by
  have hx0 : x ≠ 0 := by
    intro h
    simp [h, axisCone] at hx
  rcases (mem_axisCone_iff_chord hx0).1 hx with h | h
  · simp [coneCutoff, capCutoff_eq_one ha h]
  · simp [coneCutoff, capCutoff_eq_one ha h]

private theorem coneCutoff_smul {R a t : ℝ} (hR : 0 < R) (ht : 0 < t) {u x : V}
    (hx : R ≤ ‖x‖) (htx : R ≤ ‖t • x‖) :
    coneCutoff R a u (t • x) = coneCutoff R a u x := by
  have hhalf : R / 2 ≤ R := by linarith only [hR]
  simp only [coneCutoff, radial_transition_eq_one hR (hhalf.trans hx),
    radial_transition_eq_one hR (hhalf.trans htx), capCutoff, unitDirection_smul ht]

private theorem tsupport_coneCutoff_subset {R a : ℝ} (hR : 0 < R) (ha : 0 < a) (u : V) :
    tsupport (coneCutoff R a u) ∩ {x | R ≤ ‖x‖} ⊆ axisCone u (2 * a) := by
  let B : Set V := {x | ‖x‖ ≤ R / 2}
  let C (v : V) : Set V := {x | ‖x - ‖x‖ • v‖ ≤ a * ‖x‖}
  have hC (v : V) : IsClosed (C v) :=
    isClosed_le (continuous_id.sub (continuous_norm.smul continuous_const)).norm
      (continuous_const.mul continuous_norm)
  have hB : IsClosed B := isClosed_le continuous_norm continuous_const
  have hs : tsupport (coneCutoff R a u) ⊆ B ∪ (C u ∪ C (-u)) := by
    refine closure_minimal (fun x hx => ?_) (hB.union ((hC u).union (hC (-u))))
    by_contra hn
    rcases not_or.mp hn with ⟨hb, hc⟩
    rcases not_or.mp hc with ⟨hp, hm⟩
    have hxR : R / 2 < ‖x‖ := lt_of_not_ge hb
    have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_trans (by linarith only [hR]) hxR)
    have hcap (v : V) (hv : x ∉ C v) : capCutoff a v x = 0 := by
      apply capCutoff_eq_zero ha
      have h : a * ‖x‖ < ‖x - ‖x‖ • v‖ := lt_of_not_ge hv
      rw [norm_chord hx0, mul_comm a ‖x‖,
        mul_lt_mul_iff_of_pos_left (norm_pos_iff.mpr hx0)] at h
      exact h.le
    exact hx (by
      simp [coneCutoff, radial_transition_eq_one hR hxR.le, hcap u hp, hcap (-u) hm])
  rintro x ⟨hx, hxR⟩
  have hxR' : R ≤ ‖x‖ := hxR
  have hlt : a * ‖x‖ < (2 * a) * ‖x‖ :=
    mul_lt_mul_of_pos_right (by linarith only [ha]) (hR.trans_le hxR')
  rcases hs hx with hb | (hp | hm)
  · have hb' : ‖x‖ ≤ R / 2 := hb
    linarith only [hxR', hb', hR]
  · exact Or.inl (lt_of_le_of_lt hp hlt)
  · exact Or.inr (lt_of_le_of_lt hm hlt)

private theorem exists_axis_gap {ι : Type*} [Fintype ι] (u : ι → V)
    (hsep : Pairwise fun i j => u i ≠ u j ∧ u i ≠ -u j) :
    ∃ d : ℝ, 0 < d ∧ ∀ ⦃i j⦄, i ≠ j → d ≤ dist (u i) (u j) ∧ d ≤ dist (u i) (-u j) := by
  classical
  let s : Finset (ι × ι) := Finset.univ.filter fun p => p.1 ≠ p.2
  let f : ι × ι → ℝ := fun p => min (dist (u p.1) (u p.2)) (dist (u p.1) (-u p.2))
  by_cases hs : s.Nonempty
  · obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image s f hs
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hpsep := hsep hp'
    refine ⟨f p, lt_min (dist_pos.mpr hpsep.1) (dist_pos.mpr hpsep.2), ?_⟩
    intro i j hij
    have h := hmin (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    exact ⟨h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩
  · exact ⟨1, zero_lt_one, fun i j hij =>
      (hs ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩).elim⟩

private theorem disjoint_axisCone_of_dist {u v : V} {a : ℝ}
    (hp : 2 * a ≤ dist u v) (hm : 2 * a ≤ dist u (-v)) :
    Disjoint (axisCone u a) (axisCone v a) := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have hx0 : x ≠ 0 := by
    intro h
    simp [h, axisCone] at hx
  have hpair (p q : V) (hpq : 2 * a ≤ dist p q)
      (hxp : dist (unitDirection x) p < a) (hxq : dist (unitDirection x) q < a) : False := by
    have htri := dist_triangle_right p q (unitDirection x)
    linarith only [hpq, hxp, hxq, htri, dist_comm p (unitDirection x),
      dist_comm q (unitDirection x)]
  rcases (mem_axisCone_iff_chord hx0).1 hx with hx | hx
  · rcases (mem_axisCone_iff_chord hx0).1 hy with hy | hy
    · exact hpair u v hp hx hy
    · exact hpair u (-v) hm hx hy
  · rcases (mem_axisCone_iff_chord hx0).1 hy with hy | hy
    · apply hpair (-u) v _ hx hy
      simpa only [dist_neg_left_axis] using hm
    · apply hpair (-u) (-v) _ hx hy
      simpa only [dist_neg_neg_axis] using hp

/-- A finite family of distinct unoriented unit axes has smooth even cutoffs.
Each cutoff is one on the common ball of radius `R / 4` and on its inner cone.
On the exterior `R ≤ ‖x‖`, the topological supports lie in pairwise disjoint open
outer cones, and positive dilations within that exterior preserve each cutoff. -/
theorem exists_smooth_axis_cone_cutoffs {ι : Type*} [Fintype ι] (u : ι → V)
    (hu : ∀ i, ‖u i‖ = 1) (hsep : Pairwise fun i j => u i ≠ u j ∧ u i ≠ -u j)
    {R : ℝ} (hR : 0 < R) :
    ∃ (a : ℝ) (J : ι → V → ℝ), 0 < a ∧
      (∀ i, ContDiff ℝ ∞ (J i) ∧ Function.Even (J i) ∧
        (∀ x, J i x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, ‖x‖ ≤ R / 4 → J i x = 1) ∧
        (∀ x ∈ axisCone (u i) (a / 2), J i x = 1) ∧
        (∀ t : ℝ, t ≠ 0 → t • u i ∈ axisCone (u i) (a / 2)) ∧
        tsupport (J i) ∩ {x | R ≤ ‖x‖} ⊆ axisCone (u i) (2 * a)) ∧
      (Pairwise fun i j => Disjoint (axisCone (u i) (2 * a)) (axisCone (u j) (2 * a))) ∧
      ∀ i (x : V) (t : ℝ), 0 < t → R ≤ ‖x‖ → R ≤ ‖t • x‖ → J i (t • x) = J i x := by
  obtain ⟨d, hd, hgap⟩ := exists_axis_gap u hsep
  let a : ℝ := d / 5
  have ha : 0 < a := div_pos hd (by norm_num)
  refine ⟨a, fun i => coneCutoff R a (u i), ha, ?_, ?_, ?_⟩
  · intro i
    exact ⟨contDiff_coneCutoff hR _, coneCutoff_even R a _, coneCutoff_mem_Icc R a _,
      fun _ => coneCutoff_eq_one_of_norm_le hR,
      fun _ => coneCutoff_eq_one_of_mem_axisCone ha,
      fun _ ht => smul_mem_axisCone (hu i) (half_pos ha) ht,
      tsupport_coneCutoff_subset hR ha _⟩
  · intro i j hij
    have hda : 2 * (2 * a) ≤ d := by
      dsimp [a]
      linarith only [hd]
    exact disjoint_axisCone_of_dist (hda.trans (hgap hij).1) (hda.trans (hgap hij).2)
  · intro i x t ht hx htx
    exact coneCutoff_smul hR ht hx htx

end NLW
