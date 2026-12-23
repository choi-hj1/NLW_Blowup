module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.Gradient.Basic
import NLW.Physical.Mixed
import NLW.Physical.Slices
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! # Regularity and the equation for the difference of two waves -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

private theorem smooth_spatial_slice {z : ℝ → Space → ℝ} {I : Set ℝ} {t : ℝ}
    (hz : ContDiffOn ℝ ∞ (Function.uncurry z) (I ×ˢ (Set.univ : Set Space))) (ht : t ∈ I) :
    ContDiff ℝ ∞ (z t) := by
  have hembed : ContDiff ℝ ∞ (fun x : Space => (t, x)) := contDiff_const.prodMk contDiff_id
  have hmaps : MapsTo (fun x : Space => (t, x)) Set.univ (I ×ˢ Set.univ) :=
    fun x _ => ⟨ht, mem_univ x⟩
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    contDiffOn_univ.mp (hz.comp hembed.contDiffOn hmaps)

private theorem smooth_time_slice {z : ℝ → Space → ℝ} {I : Set ℝ}
    (hz : ContDiffOn ℝ ∞ (Function.uncurry z) (I ×ˢ (Set.univ : Set Space))) (x : Space) :
    ContDiffOn ℝ ∞ (fun t => z t x) I := by
  have hembed : ContDiff ℝ ∞ (fun t : ℝ => (t, x)) := contDiff_id.prodMk contDiff_const
  have hmaps : MapsTo (fun t : ℝ => (t, x)) I (I ×ˢ Set.univ) :=
    fun _ ht => ⟨ht, mem_univ x⟩
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using
    hz.comp hembed.contDiffOn hmaps

private theorem smooth_global_time_slice {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (x : Space) : ContDiff ℝ ∞ (fun t => f t x) := by
  have hembed : ContDiff ℝ ∞ (fun t : ℝ => (t, x)) := contDiff_id.prodMk contDiff_const
  simpa only [Function.comp_def, Function.uncurry_apply_pair] using hf.comp hembed

private theorem hasDerivAt_time_slice_within {z : ℝ → Space → ℝ} {S t : ℝ}
    (hz : ContDiffOn ℝ ∞ (Function.uncurry z) (Set.Ico 0 S ×ˢ (Set.univ : Set Space)))
    (ht : t ∈ Set.Ioo 0 S) (x : Space) :
    HasDerivAt (fun s => z s x) (derivWithin (fun s => z s x) (Set.Ico 0 S) t) t := by
  have hnear : Set.Ico 0 S ∈ 𝓝 t := Ico_mem_nhds_iff.mpr ht
  rw [derivWithin_of_mem_nhds hnear]
  exact (((smooth_time_slice hz x).contDiffAt hnear).differentiableAt (by simp)).hasDerivAt

private theorem hasDerivAt_gradient_slice_within {z : ℝ → Space → ℝ} {S t : ℝ}
    (hz : ContDiffOn ℝ ∞ (Function.uncurry z) (Set.Ico 0 S ×ˢ (Set.univ : Set Space)))
    (ht : t ∈ Set.Ioo 0 S) (x : Space) :
    HasDerivAt (fun s => gradient (z s) x)
      (gradient (fun y => derivWithin (fun s => z s y) (Set.Ico 0 S) t) x) t := by
  have hnear : Set.Ico 0 S ∈ 𝓝 t := Ico_mem_nhds_iff.mpr ht
  have hzAt : ContDiffAt ℝ ∞ (Function.uncurry z) (t, x) :=
    hz.contDiffAt (prod_mem_nhds hnear univ_mem)
  simpa only [derivWithin_of_mem_nhds hnear] using hasDerivAt_spatial_gradient hzAt

/-- Smoothness on a forward cylinder gives regularity of the field, within-time
velocity and within-time acceleration on a shorter closed cylinder. -/
theorem wave_difference_regular_on_closed_interval {z : ℝ → Space → ℝ} {S b : ℝ}
    (hz : ContDiffOn ℝ ∞ (Function.uncurry z) (Set.Ico 0 S ×ˢ (Set.univ : Set Space)))
    (hbS : b < S) :
    let v := fun (t : ℝ) (x : Space) => derivWithin (fun s => z s x) (Set.Ico 0 S) t
    let a := fun (t : ℝ) (x : Space) => derivWithin (fun s => v s x) (Set.Ico 0 S) t
    let slab := Set.Icc 0 b ×ˢ (Set.univ : Set Space)
    ContinuousOn (Function.uncurry z) slab ∧
    ContinuousOn (Function.uncurry v) slab ∧
    ContinuousOn (Function.uncurry a) slab ∧
    ContinuousOn (fun q : ℝ × Space => gradient (z q.1) q.2) slab ∧
    ContinuousOn (fun q : ℝ × Space => gradient (v q.1) q.2) slab ∧
    (∀ t ∈ Set.Icc 0 b, ContDiff ℝ ∞ (z t)) ∧
    (∀ t ∈ Set.Icc 0 b, ContDiff ℝ ∞ (v t)) ∧
    (∀ t ∈ Set.Ioo 0 b, ∀ x, HasDerivAt (fun s => z s x) (v t x) t) ∧
    (∀ t ∈ Set.Ioo 0 b, ∀ x, HasDerivAt (fun s => v s x) (a t x) t) ∧
    (∀ t ∈ Set.Ioo 0 b, ∀ x, HasDerivAt (fun s => gradient (z s) x) (gradient (v t) x) t) := by
  have hclosed : Set.Icc 0 b ⊆ Set.Ico 0 S := fun _ ht => ⟨ht.1, ht.2.trans_lt hbS⟩
  have hinterior : Set.Ioo 0 b ⊆ Set.Ioo 0 S := fun _ ht => ⟨ht.1, ht.2.trans hbS⟩
  have hslab : Set.Icc 0 b ×ˢ (Set.univ : Set Space) ⊆ Set.Ico 0 S ×ˢ Set.univ :=
    Set.prod_mono hclosed (Subset.rfl)
  have hv := contDiffOn_time_derivWithin hz
  have ha := contDiffOn_time_derivWithin hv
  have hgz := contDiffOn_spatial_gradient hz
  have hgv := contDiffOn_spatial_gradient hv
  exact ⟨hz.continuousOn.mono hslab, hv.continuousOn.mono hslab, ha.continuousOn.mono hslab,
    hgz.continuousOn.mono hslab, hgv.continuousOn.mono hslab,
    fun _ ht => smooth_spatial_slice hz (hclosed ht),
    fun _ ht => smooth_spatial_slice hv (hclosed ht),
    fun _ ht => hasDerivAt_time_slice_within hz (hinterior ht),
    fun _ ht => hasDerivAt_time_slice_within hv (hinterior ht),
    fun _ ht => hasDerivAt_gradient_slice_within hz (hinterior ht)⟩

/-- The difference of fields is smooth on the forward time slab if one field is
smooth there and the other is globally smooth. -/
theorem contDiffOn_wave_difference {u f : ℝ → Space → ℝ} {p : ℕ} {u₀ u₁ : Space → ℝ} {S : ℝ}
    (hu : IsForwardSolution p u₀ u₁ S u) (hf : ContDiff ℝ ∞ (Function.uncurry f)) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun t x => u t x - f t x))
      (Set.Ico 0 S ×ˢ (Set.univ : Set Space)) := by
  have hU : ContDiffOn ℝ ∞ (Function.uncurry u) (Set.Ico 0 S ×ˢ (Set.univ : Set Space)) := hu.2.1
  change ContDiffOn ℝ ∞ (fun z : ℝ × Space => u z.1 z.2 - f z.1 z.2) _
  simpa only [Function.uncurry, Pi.sub_apply] using hU.sub hf.contDiffOn

/-- Taking the within-interval velocity of the difference subtracts the two
velocities, including at the initial time. -/
theorem wave_difference_velocity {u f : ℝ → Space → ℝ} {p : ℕ} {u₀ u₁ : Space → ℝ}
    {S t : ℝ} (hu : IsForwardSolution p u₀ u₁ S u)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (ht : t ∈ Set.Ico 0 S) (x : Space) :
    derivWithin (fun s => u s x - f s x) (Set.Ico 0 S) t =
      derivWithin (fun s => u s x) (Set.Ico 0 S) t - deriv (fun s => f s x) t := by
  have hud := ((smooth_time_slice hu.2.1 x) t ht).differentiableWithinAt (by simp)
  have hfd := ((smooth_global_time_slice hf x).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)) t
  rw [derivWithin_fun_sub hud hfd.differentiableWithinAt,
    hfd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ico 0 S t ht)]

/-- The difference satisfies the subtracted equations at each interior spacetime
point where the smooth comparison field satisfies its equation. -/
theorem wave_difference_equation {u f : ℝ → Space → ℝ} {p : ℕ} {u₀ u₁ : Space → ℝ}
    {S t : ℝ} (hu : IsForwardSolution p u₀ u₁ S u)
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (ht : t ∈ Set.Ioo 0 S) (x : Space)
    (hfPDE : deriv (fun s => deriv (fun r => f r x) s) t -
      Laplacian.laplacian (f t) x + f t x ^ p = 0) :
    let z := fun (s : ℝ) (y : Space) => u s y - f s y
    let v := fun (s : ℝ) (y : Space) => derivWithin (fun r => z r y) (Set.Ico 0 S) s
    let a := fun (s : ℝ) (y : Space) => derivWithin (fun r => v r y) (Set.Ico 0 S) s
    a t x - Laplacian.laplacian (z t) x = f t x ^ p - u t x ^ p := by
  have ht' : t ∈ Set.Ico 0 S := Ioo_subset_Ico_self ht
  let ut := fun (s : ℝ) (y : Space) => derivWithin (fun r => u r y) (Set.Ico 0 S) s
  let ft := fun s : ℝ => deriv (fun r => f r x) s
  have hut : ContDiffOn ℝ ∞ (Function.uncurry ut) (Set.Ico 0 S ×ˢ (Set.univ : Set Space)) :=
    contDiffOn_time_derivWithin hu.2.1
  have hft : ContDiff ℝ ∞ ft := ContDiff.deriv' (by simpa using smooth_global_time_slice hf x)
  have hdUt := ((smooth_time_slice hut x) t ht').differentiableWithinAt (by simp)
  have hdFt := (hft.differentiable (by simp)) t
  have hvelocityEq : EqOn (fun s => derivWithin (fun r => u r x - f r x) (Set.Ico 0 S) s)
      (fun s => ut s x - ft s) (Set.Ico 0 S) := fun _ hs => wave_difference_velocity hu hf hs x
  have hacc : derivWithin (fun s => derivWithin (fun r => u r x - f r x) (Set.Ico 0 S) s)
      (Set.Ico 0 S) t = derivWithin (fun s => ut s x) (Set.Ico 0 S) t - deriv ft t := by
    have hftDeriv : derivWithin ft (Set.Ico 0 S) t = deriv ft t :=
      derivWithin_of_mem_nhds (Ico_mem_nhds_iff.mpr ht)
    rw [derivWithin_congr hvelocityEq (hvelocityEq ht'),
      derivWithin_fun_sub hdUt hdFt.differentiableWithinAt, hftDeriv]
  have huSpace : ContDiffAt ℝ 2 (u t) x := (smooth_spatial_slice hu.2.1 ht').contDiffAt.of_le (by simp)
  have hfSpace : ContDiffAt ℝ 2 (f t) x :=
    (smooth_spatial_slice hf.contDiffOn ht').contDiffAt.of_le (by simp)
  have hLap : Laplacian.laplacian (fun y => u t y - f t y) x =
      Laplacian.laplacian (u t) x - Laplacian.laplacian (f t) x := huSpace.laplacian_sub hfSpace
  have huPDE : derivWithin (fun s => ut s x) (Set.Ico 0 S) t -
      Laplacian.laplacian (u t) x + u t x ^ p = 0 := hu.2.2.2 t ht' x
  dsimp only
  rw [hacc, hLap]
  change deriv ft t - Laplacian.laplacian (f t) x + f t x ^ p = 0 at hfPDE
  linarith only [huPDE, hfPDE]

end NLW

end
