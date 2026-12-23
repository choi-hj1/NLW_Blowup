module

public import NLW.Statement
import NLW.Cauchy.Glue
import NLW.Physical.ConeCutoff
import NLW.Physical.ConeEstimate
import NLW.Physical.PowerBound
import NLW.Physical.Slices
import NLW.Physical.WaveDifference
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniqueness on the overlap of two forward wave solutions -/

public section

open Function Set
open scoped ContDiff

namespace NLW

/-- A forward solution restricts to every shorter positive lifespan, with the
same within derivatives at the initial slice. -/
theorem IsForwardSolution.mono_lifespan {p : ℕ} {u₀ u₁ : Space → ℝ} {S b : ℝ}
    {u : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ S u) (hb : 0 < b) (hbS : b ≤ S) :
    IsForwardSolution p u₀ u₁ b u := by
  have htime : Ico 0 b ⊆ Ico 0 S := Ico_subset_Ico le_rfl hbS
  have hv (x : Space) : EqOn (derivWithin (u · x) (Ico 0 S))
      (derivWithin (u · x) (Ico 0 b)) (Ico 0 b) :=
    fun _ ht => derivWithin_Ico_eq_of_eqOn hbS (fun _ _ => rfl) ht
  refine ⟨hb, hu.2.1.mono (prod_mono htime Subset.rfl), ?_, ?_⟩
  · intro x
    have hzero : (0 : ℝ) ∈ Ico 0 b := ⟨le_rfl, hb⟩
    exact ⟨(hu.2.2.1 x).1, (hv x hzero).symm.trans (hu.2.2.1 x).2⟩
  · intro t ht x
    have hsecond := derivWithin_Ico_eq_of_eqOn hbS (hv x) ht
    change derivWithin (derivWithin (u · x) (Ico 0 b)) (Ico 0 b) t -
      Laplacian.laplacian (u t) x + u t x ^ p = 0
    rw [← hsecond]
    exact hu.2.2.2 t (htime ht) x

private theorem time_slice_contDiffOn {u : ℝ → Space → ℝ} {S : ℝ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (Ico 0 S ×ˢ (univ : Set Space))) (x : Space) :
    ContDiffOn ℝ ∞ (u · x) (Ico 0 S) := by
  have hembed : ContDiff ℝ ∞ (fun t : ℝ => (t, x)) := contDiff_id.prodMk contDiff_const
  exact hu.comp hembed.contDiffOn (fun _ ht => ⟨ht, mem_univ x⟩)

private theorem space_slice_contDiffAt {u : ℝ → Space → ℝ} {S t : ℝ} {x : Space}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (Ico 0 S ×ˢ (univ : Set Space)))
    (ht : t ∈ Ico 0 S) : ContDiffAt ℝ 2 (u t) x := by
  have hembed : ContDiff ℝ ∞ (fun y : Space => (t, y)) := contDiff_const.prodMk contDiff_id
  have h : ContDiffOn ℝ ∞ (u t) univ := hu.comp hembed.contDiffOn (fun y _ => ⟨ht, mem_univ y⟩)
  exact (contDiffOn_univ.mp h).contDiffAt.of_le (by simp)

private theorem derivWithin_sub_fields {u v : ℝ → Space → ℝ} {S t : ℝ}
    (hu : ContDiffOn ℝ ∞ (uncurry u) (Ico 0 S ×ˢ (univ : Set Space)))
    (hv : ContDiffOn ℝ ∞ (uncurry v) (Ico 0 S ×ˢ (univ : Set Space)))
    (ht : t ∈ Ico 0 S) (x : Space) :
    derivWithin (fun s => u s x - v s x) (Ico 0 S) t =
      derivWithin (u · x) (Ico 0 S) t - derivWithin (v · x) (Ico 0 S) t :=
  derivWithin_fun_sub ((time_slice_contDiffOn hu x t ht).differentiableWithinAt (by simp))
    ((time_slice_contDiffOn hv x t ht).differentiableWithinAt (by simp))

private theorem wave_difference_same_lifespan {p : ℕ} {u₀ u₁ : Space → ℝ} {S t : ℝ}
    {u v : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ S u)
    (hv : IsForwardSolution p u₀ u₁ S v) (ht : t ∈ Ico 0 S) (x : Space) :
    let z := fun (s : ℝ) (y : Space) => u s y - v s y
    let w := fun (s : ℝ) (y : Space) => derivWithin (z · y) (Ico 0 S) s
    derivWithin (w · x) (Ico 0 S) t - Laplacian.laplacian (z t) x =
      v t x ^ p - u t x ^ p := by
  let ut := fun (s : ℝ) (y : Space) => derivWithin (u · y) (Ico 0 S) s
  let vt := fun (s : ℝ) (y : Space) => derivWithin (v · y) (Ico 0 S) s
  have hU : ContDiffOn ℝ ∞ (uncurry u) (Ico 0 S ×ˢ (univ : Set Space)) := hu.2.1
  have hV : ContDiffOn ℝ ∞ (uncurry v) (Ico 0 S ×ˢ (univ : Set Space)) := hv.2.1
  have hfirst : EqOn (fun s => derivWithin (fun r => u r x - v r x) (Ico 0 S) s)
      (fun s => ut s x - vt s x) (Ico 0 S) := fun _ hs => derivWithin_sub_fields hU hV hs x
  have hacc : derivWithin (fun s => derivWithin (fun r => u r x - v r x) (Ico 0 S) s)
      (Ico 0 S) t = derivWithin (ut · x) (Ico 0 S) t - derivWithin (vt · x) (Ico 0 S) t := by
    rw [derivWithin_congr hfirst (hfirst ht)]
    exact derivWithin_sub_fields (contDiffOn_time_derivWithin hU) (contDiffOn_time_derivWithin hV) ht x
  have hlap : Laplacian.laplacian (fun y => u t y - v t y) x =
      Laplacian.laplacian (u t) x - Laplacian.laplacian (v t) x :=
    (space_slice_contDiffAt hU ht).laplacian_sub (space_slice_contDiffAt hV ht)
  have huEq : derivWithin (ut · x) (Ico 0 S) t -
      Laplacian.laplacian (u t) x + u t x ^ p = 0 := hu.2.2.2 t ht x
  have hvEq : derivWithin (vt · x) (Ico 0 S) t -
      Laplacian.laplacian (v t) x + v t x ^ p = 0 := hv.2.2.2 t ht x
  dsimp only
  rw [hacc, hlap]
  linarith only [huEq, hvEq]

private theorem agree_on_cone_of_same_lifespan {p : ℕ} {u₀ u₁ : Space → ℝ} {S b R : ℝ}
    {u v : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ S u)
    (hv : IsForwardSolution p u₀ u₁ S v) (hb : 0 < b) (hbS : b < S) (hbR : b < R) :
    ∀ t ∈ Icc 0 b, ∀ x, ‖x‖ < R - t → u t x = v t x := by
  have hU : ContDiffOn ℝ ∞ (uncurry u) (Ico 0 S ×ˢ (univ : Set Space)) := hu.2.1
  have hV : ContDiffOn ℝ ∞ (uncurry v) (Ico 0 S ×ˢ (univ : Set Space)) := hv.2.1
  have hcone : closedTruncatedCone R b ⊆ Ico 0 S ×ˢ (univ : Set Space) :=
    fun q hq => ⟨⟨hq.1.1, hq.1.2.trans_lt hbS⟩, mem_univ q.2⟩
  obtain ⟨C, hC, hbound⟩ := exists_uniform_reaction_mul_le_of_isCompact p
    (isCompact_closedTruncatedCone R b) (hU.continuousOn.mono hcone) (hV.continuousOn.mono hcone)
  let z := fun (s : ℝ) (x : Space) => u s x - v s x
  let w := fun (s : ℝ) (x : Space) => derivWithin (z · x) (Ico 0 S) s
  let acc := fun (s : ℝ) (x : Space) => derivWithin (w · x) (Ico 0 S) s
  have hZ : ContDiffOn ℝ ∞ (uncurry z) (Ico 0 S ×ˢ (univ : Set Space)) := by
    change ContDiffOn ℝ ∞ (fun q : ℝ × Space => u q.1 q.2 - v q.1 q.2) _
    simpa only [uncurry, Pi.sub_apply] using hU.sub hV
  obtain ⟨hzc, hwc, hac, hgzc, hgwc, hzslice, hwslice, hzt, hwt, hgzt⟩ :=
    wave_difference_regular_on_closed_interval hZ hbS
  have hz0 (x : Space) : z 0 x = 0 := sub_eq_zero.mpr
    ((hu.2.2.1 x).1.trans (hv.2.2.1 x).1.symm)
  have hw0 (x : Space) : w 0 x = 0 := by
    change derivWithin (fun s => u s x - v s x) (Ico 0 S) 0 = 0
    rw [derivWithin_sub_fields hU hV ⟨le_rfl, hu.1⟩ x]
    exact sub_eq_zero.mpr ((hu.2.2.1 x).2.trans (hv.2.2.1 x).2.symm)
  have hreact (t : ℝ) (ht : t ∈ Ioo 0 b) (x : Space) (hx : ‖x‖ < R - t) :
      w t x * (acc t x - Laplacian.laplacian (z t) x + z t x) ≤ C * (z t x ^ 2 + w t x ^ 2) := by
    have hpoint : (t, x) ∈ closedTruncatedCone R b := ⟨Ioo_subset_Icc_self ht, hx.le⟩
    have heq : acc t x - Laplacian.laplacian (z t) x = v t x ^ p - u t x ^ p :=
      wave_difference_same_lifespan hu hv ⟨ht.1.le, ht.2.trans hbS⟩ x
    calc
      _ = (u t x - v t x - (u t x ^ p - v t x ^ p)) * w t x := by
        rw [heq]
        dsimp only [z]
        ring
      _ ≤ _ := hbound (t, x) hpoint (w t x)
  intro t ht x hx
  exact sub_eq_zero.mp (eq_zero_of_wave_difference_on_cone z w acc hb hbR hC
    hzc hwc hac hgzc hgwc hzslice hwslice hzt hwt hgzt
    (fun y _ => hz0 y) (fun y _ => hw0 y) hreact t ht x hx)

/-- Two classical forward solutions with the same Cauchy data agree on their
common lifespan, for all spatial points. -/
theorem IsForwardSolution.eq_on_overlap {p : ℕ} {u₀ u₁ : Space → ℝ} {S T : ℝ}
    {u v : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ S u)
    (hv : IsForwardSolution p u₀ u₁ T v) :
    ∀ t ∈ Ico 0 S, t ∈ Ico 0 T → ∀ x, u t x = v t x := by
  intro t htS htT x
  have hST : 0 < min S T := lt_min hu.1 hv.1
  have htST : t < min S T := lt_min htS.2 htT.2
  obtain ⟨b, htb, hbST⟩ := exists_between htST
  let R := b + ‖x‖ + 1
  have hbR : b < R := by dsimp only [R]; linarith only [norm_nonneg x]
  have hxR : ‖x‖ < R - t := by dsimp only [R]; linarith only [htb]
  exact agree_on_cone_of_same_lifespan (hu.mono_lifespan hST (min_le_left S T))
    (hv.mono_lifespan hST (min_le_right S T)) (htS.1.trans_lt htb) hbST hbR
    t ⟨htS.1, htb.le⟩ x hxR

/-- A nonextendible forward solution has lifespan at least that of any
forward solution with the same data. -/
theorem IsForwardSolution.lifespan_le_of_no_extension {p : ℕ} {u₀ u₁ : Space → ℝ} {S T : ℝ}
    {u v : ℝ → Space → ℝ} (hu : IsForwardSolution p u₀ u₁ S u)
    (hv : IsForwardSolution p u₀ u₁ T v)
    (hmax : ¬ ∃ (R : ℝ) (w : ℝ → Space → ℝ), S < R ∧ IsForwardSolution p u₀ u₁ R w ∧
      ∀ t ∈ Ico 0 S, ∀ x, w t x = u t x) : T ≤ S := by
  apply le_of_not_gt
  intro hST
  exact hmax ⟨T, v, hST, hv, fun t ht x => hv.eq_on_overlap hu t ⟨ht.1, ht.2.trans hST⟩ ht x⟩

end NLW

end
