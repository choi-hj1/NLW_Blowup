module

public import NLW.Statement

/-! # First threshold times for agreeing continuous solutions -/

public section

open Filter Function Set
open scoped Topology

namespace NLW

/-- If continuous solutions agree before their respective first hits, increasing the
amplitude threshold can only delay the first hit. -/
theorem monotone_threshold_times {u : ℕ → ℝ → Space → ℝ} {T R : ℕ → ℝ}
    (hu : ∀ n, Continuous (uncurry (u n))) (hpos : ∀ n, 0 < T n)
    (hR : StrictMono R)
    (hbelow : ∀ n, ∀ t ∈ Ico 0 (T n), ∀ x, |u n t x| < R n)
    (hhit : ∀ n, ∃ x, |u n (T n) x| = R n)
    (hagree : ∀ n m t, t ∈ Ico 0 (T n) → t ∈ Ico 0 (T m) → ∀ x, u n t x = u m t x) :
    Monotone T := by
  intro n m hnm
  apply le_of_not_gt
  intro hmn
  obtain ⟨x, hx⟩ := hhit m
  have heq : EqOn (fun t ↦ u n t x) (fun t ↦ u m t x) (Ico 0 (T m)) :=
    fun t ht ↦ hagree n m t ⟨ht.1, ht.2.trans hmn⟩ ht x
  have hend : T m ∈ closure (Ico 0 (T m)) := by
    rw [closure_Ico (hpos m).ne]
    exact ⟨(hpos m).le, le_rfl⟩
  have heq_end : u n (T m) x = u m (T m) x :=
    heq.closure ((hu n).uncurry_right x) ((hu m).uncurry_right x) hend
  have hlt := hbelow n (T m) ⟨(hpos m).le, hmn⟩ x
  rw [heq_end, hx] at hlt
  exact (not_lt_of_ge (hR.monotone hnm)) hlt

/-- If the thresholds tend to infinity and their first hitting times are bounded,
any function agreeing with the solutions before their first hits has arbitrarily
large amplitude arbitrarily close to the supremum of the hitting times from below. -/
theorem exists_large_amplitude_near_sSup_threshold_times
    {u : ℕ → ℝ → Space → ℝ} {T R : ℕ → ℝ} {B : ℝ}
    (hu : ∀ n, Continuous (uncurry (u n))) (hpos : ∀ n, 0 < T n)
    (hbound : ∀ n, T n ≤ B) (hR : StrictMono R) (hRlim : Tendsto R atTop atTop)
    (hbelow : ∀ n, ∀ t ∈ Ico 0 (T n), ∀ x, |u n t x| < R n)
    (hhit : ∀ n, ∃ x, |u n (T n) x| = R n)
    (hagree : ∀ n m t, t ∈ Ico 0 (T n) → t ∈ Ico 0 (T m) → ∀ x, u n t x = u m t x)
    (U : ℝ → Space → ℝ) (hU : ∀ n, ∀ t ∈ Ico 0 (T n), ∀ x, U t x = u n t x) :
    ∀ M δ : ℝ, 0 < δ →
      ∃ t ∈ Ico 0 (sSup (range T)), sSup (range T) - δ < t ∧ ∃ x, M < |U t x| := by
  intro M δ hδ
  let S := sSup (range T)
  have hmono := monotone_threshold_times hu hpos hR hbelow hhit hagree
  have hbdd : BddAbove (range T) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hbound n⟩
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (range_nonempty T) (sub_lt_self S hδ)
  obtain ⟨l, hl⟩ := eventually_atTop.mp (hRlim.eventually_gt_atTop M)
  let n := max k l
  have hclose : S - δ < T n := hk.trans_le (hmono (le_max_left k l))
  have hlarge : M < R n := hl n (le_max_right k l)
  obtain ⟨x, hx⟩ := hhit n
  have habs : Continuous (fun t ↦ |u n t x|) := ((hu n).uncurry_right x).abs
  have hnear : ∀ᶠ t in 𝓝[<] (T n), M < |u n t x| :=
    (continuousAt_const.eventually_lt habs.continuousAt (hx ▸ hlarge)).filter_mono
      nhdsWithin_le_nhds
  have hleft : ∀ᶠ t in 𝓝[<] (T n), t ∈ Ioo (max 0 (S - δ)) (T n) :=
    Ioo_mem_nhdsLT (max_lt (hpos n) hclose)
  obtain ⟨t, ht, htx⟩ := (hleft.and hnear).exists
  have ht' : t ∈ Ico 0 (T n) := ⟨(le_max_left _ _).trans ht.1.le, ht.2⟩
  refine ⟨t, ⟨ht'.1, ht.2.trans_le (le_csSup hbdd (mem_range_self n))⟩,
    (le_max_right _ _).trans_lt ht.1, x, ?_⟩
  rw [hU n t ht' x]
  exact htx

end NLW
