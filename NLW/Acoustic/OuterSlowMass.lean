module

public import NLW.Acoustic.OuterSlowWords
import all NLW.Angular.RoundSlowAllTimeWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed derivatives of the slow time coefficient

(6.9) (Section 6.3) on the slow disks. There the time coefficient is `A = 1 / R - 1 + s - ε² c₀`, up
to all orders. The estimates of Lemma 4.7 for the mixed derivatives of the velocity `R` give the
same estimates for `1 / R`. All mixed derivatives of `A` of positive order are therefore `O(ε² / s ^
j)`, with `j` the number of time derivatives, except that `A_s` has the leading term one.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- Mixed bounds for the words of `1 / R + s - 1 - c` from those of the words of `R`. -/
theorem exists_outerSlow_mass_bound (N : ℕ) {B T : ℝ} (hB : 0 ≤ B) (hT : 0 ≤ T) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} {I : Set ℝ} (_hI : UniqueDiffOn ℝ I) {V : List ι → ℝ → ℝ}
      {δ c : ℝ} (_hδ : 0 ≤ δ) (_ht : ∀ t ∈ I, 0 < t ∧ δ ≤ t ∧ t ≤ T)
      (_hreg : ∀ (j : ℕ) (w : List ι), w.length + j ≤ N → ContDiffOn ℝ j (V w) I)
      (_hV₀ : ∀ t ∈ I, 1 / 2 ≤ V [] t)
      (_hV : ∀ (j : ℕ) (w : List ι), 0 < j + w.length → j + w.length ≤ N → ∀ t ∈ I,
        |iteratedDerivWithin j (V w) I t| ≤ B * δ / t ^ j),
      ∀ (j : ℕ) (w : List ι), 0 < j + w.length → j + w.length ≤ N → ∀ t ∈ I,
        |iteratedDerivWithin j (fun s => roundSlowSpatialQuotient (fun v => V v s)
            (fun v : List ι => if v.isEmpty then (1 : ℝ) else 0) w +
              (if w.isEmpty then s - 1 - c else 0)) I t -
          (if w.isEmpty ∧ j = 1 then 1 else 0)| ≤ C * δ / t ^ j := by
  obtain ⟨C, hC, hrec⟩ := exists_slowMixedWord_reciprocal_small N N hB hT
  refine ⟨C, hC, ?_⟩
  intro ι I hI V δ c hδ ht hreg hV₀ hV j w hp hw t htI
  obtain ⟨htpos, hδt, htT⟩ := ht t htI
  let U (w : List ι) (s : ℝ) := roundSlowSpatialQuotient (fun v => V v s)
    (fun v : List ι => if v.isEmpty then (1 : ℝ) else 0) w
  have hne (s : ℝ) (hs : s ∈ I) : V [] s ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hV₀ s hs)).ne'
  have hU (i : ℕ) (v : List ι) (hv : v.length + i ≤ N) : ContDiffOn ℝ i (U v) I :=
    contDiffOn_roundSlowSpatialQuotient (N := N - i) (n := (i : ℕ∞ω)) (f := V)
      (g := fun v _ => if v.isEmpty then (1 : ℝ) else 0) hne (fun u hu => hreg i u (by omega))
      (fun _ _ => contDiffOn_const) v (by omega)
  have h := hrec (V := fun i v => iteratedDerivWithin i (V v) I t)
    (U := fun i v => iteratedDerivWithin i (U v) I t) htpos hδ (hδt.trans htT) (hV₀ t htI)
    (fun i v _ hi => ?_) (fun i v _ hi₀ hi => ?_) j w (by omega) hp hw
  · have haff : ContDiffOn ℝ j (fun s : ℝ => if w.isEmpty then s - 1 - c else 0) I := by
      cases w with
      | nil => exact (contDiffOn_id.sub contDiffOn_const).sub contDiffOn_const
      | cons _ _ => exact contDiffOn_const
    change |iteratedDerivWithin j (fun s => U w s + if w.isEmpty then s - 1 - c else 0) I t - _| ≤ _
    rw [iteratedDerivWithin_fun_add htI hI (hU j w (by omega) t htI) (haff t htI),
      iteratedDerivWithin_slowAffineMassTable hI htI c]
    have he : slowAffineMassTable t c j w = if w.isEmpty ∧ j = 1 then 1 else 0 := by
      cases w with
      | nil =>
        have hj : j ≠ 0 := fun h => by simp [h] at hp
        simp [slowAffineMassTable, hj]
      | cons _ _ => simp [slowAffineMassTable]
    rw [he, add_sub_cancel_right]
    exact (le_div_iff₀ (pow_pos htpos j)).mpr h
  · have hh := iteratedDerivWithin_slowMixedWord_product hI htI i v (f := V) (q := U)
      (g := fun w _ => if w.isEmpty then 1 else 0)
      (fun u hu => hreg i u (by omega)) (fun u hu => hU i u (by omega))
      (fun s hs => roundSlowSpatialQuotient_product (f := fun v => V v s) (hne s hs)
        (fun v : List ι => if v.isEmpty then (1 : ℝ) else 0) v)
    convert hh using 1
    cases i <;> cases v <;> simp [slowConstantTable, iteratedDerivWithin_const]
  · exact (le_div_iff₀ (pow_pos htpos i)).mp (hV i v hi₀ hi t htI)

end NLW
