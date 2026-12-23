module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict scalar barriers

A positive derivative at a zero forces smaller values immediately to its left.
This excludes a first zero for a function that starts positive and yields strict
trapping between two levels whose contact derivatives point inward.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- A real function continuous on `[a, ∞)` stays positive if it starts positive
and has a strictly positive derivative at every later zero. -/
theorem pos_of_hasDerivAt_pos_at_zeros {f : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f (Ici a)) (ha : 0 < f a)
    (hzero : ∀ t > a, f t = 0 → ∃ d > 0, HasDerivAt f d t) :
    ∀ t ≥ a, 0 < f t := by
  have continuousOn_interval (b : ℝ) : ContinuousOn f (Icc a b) :=
    hf.mono fun _ hx => hx.1
  have exists_zero {b : ℝ} (hab : a ≤ b) (hb : f b ≤ 0) :
      ∃ u ∈ Icc a b, f u = 0 :=
    intermediate_value_Icc' hab (continuousOn_interval b) ⟨hb, ha.le⟩
  intro t hat
  by_contra! ht
  let zeros := Icc a t ∩ f ⁻¹' ({0} : Set ℝ)
  have hclosed : IsClosed zeros :=
    (continuousOn_interval t).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hcompact : IsCompact zeros := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  have hnonempty : zeros.Nonempty := by
    obtain ⟨u, hu, hfu⟩ := exists_zero hat ht
    exact ⟨u, hu, mem_singleton_iff.mpr hfu⟩
  obtain ⟨z, hz, hfirst⟩ := hcompact.exists_isLeast hnonempty
  have hfz : f z = 0 := mem_singleton_iff.mp hz.2
  have haz : a < z := lt_of_le_of_ne hz.1.1 fun heq => ha.ne' (heq ▸ hfz)
  obtain ⟨d, hd, hderiv⟩ := hzero z haz hfz
  have hslope : ∀ᶠ u in 𝓝[<] z, 0 < slope f z u :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hderiv).1 (Ioi_mem_nhds hd)
  have hnear : ∀ᶠ u in 𝓝[<] z, u ∈ Ioo a z ∧ f u < f z := by
    filter_upwards [Ioo_mem_nhdsLT haz, hslope] with u hu hs
    rw [slope_comm f z u] at hs
    exact ⟨hu, (slope_pos_iff_of_le hu.2.le).mp hs⟩
  obtain ⟨u, hu, hfu⟩ := hnear.exists
  rw [hfz] at hfu
  obtain ⟨v, hv, hfv⟩ := exists_zero hu.1.le hfu.le
  have hvz : v < z := hv.2.trans_lt hu.2
  have hv_zero : v ∈ zeros :=
    ⟨⟨hv.1, hvz.le.trans hz.1.2⟩, mem_singleton_iff.mpr hfv⟩
  exact (not_le_of_gt hvz) (hfirst hv_zero)

/-- A real function continuous on `[a, ∞)` stays in `(l, r)` if it starts there
and has a positive derivative at every later contact with `l` and a negative
derivative at every later contact with `r`. -/
theorem mem_Ioo_of_hasDerivAt_inward {f : ℝ → ℝ} {a l r : ℝ}
    (hf : ContinuousOn f (Ici a)) (ha : f a ∈ Ioo l r)
    (hl : ∀ t > a, f t = l → ∃ d > 0, HasDerivAt f d t)
    (hr : ∀ t > a, f t = r → ∃ d < 0, HasDerivAt f d t) :
    ∀ t ≥ a, f t ∈ Ioo l r := by
  have hleft : ∀ t ≥ a, 0 < f t - l := by
    refine pos_of_hasDerivAt_pos_at_zeros (hf.sub continuousOn_const) (sub_pos.mpr ha.1) ?_
    intro t ht hcontact
    obtain ⟨d, hd, hderiv⟩ := hl t ht (sub_eq_zero.mp hcontact)
    exact ⟨d, hd, hderiv.sub_const l⟩
  have hright : ∀ t ≥ a, 0 < r - f t := by
    refine pos_of_hasDerivAt_pos_at_zeros (continuousOn_const.sub hf) (sub_pos.mpr ha.2) ?_
    intro t ht hcontact
    obtain ⟨d, hd, hderiv⟩ := hr t ht (sub_eq_zero.mp hcontact).symm
    exact ⟨-d, neg_pos.mpr hd, hderiv.const_sub r⟩
  intro t ht
  exact ⟨sub_pos.mp (hleft t ht), sub_pos.mp (hright t ht)⟩

end NLW
