module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# The first positive zero of the power oscillator

Positive position forces the velocity to decrease. A negative velocity at time one
gives a linear upper bound on the position if it stays positive.
-/

public section

namespace NLW

open Set

variable {p : ℕ} {P v : ℝ → ℝ}

/-- The oscillator velocity is strictly decreasing on a closed interval if the position
is positive in its interior. -/
theorem oscillator_velocity_strictAntiOn {a b : ℝ}
    (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t) (hpos : ∀ t ∈ Ioo a b, 0 < P t) :
    StrictAntiOn v (Icc a b) := by
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun t => (hv t).continuousAt
  apply strictAntiOn_of_deriv_neg (convex_Icc a b) hvc.continuousOn
  rw [interior_Icc]
  intro t ht
  rw [(hv t).deriv]
  exact neg_neg_of_pos (pow_pos (hpos t ht) p)

/-- Starting at a positive position with zero velocity, the oscillator reaches a first
positive zero in finite time. Its velocity is negative up to and including that zero. -/
theorem oscillator_exists_first_positive_zero
    (hP : ∀ t, HasDerivAt P (v t) t) (hv : ∀ t, HasDerivAt v (-(P t ^ p)) t)
    (hP0 : 0 < P 0) (hv0 : v 0 = 0) :
    ∃ a : ℝ, 0 < a ∧ P a = 0 ∧ (∀ t ∈ Ico 0 a, 0 < P t) ∧
      (∀ t ∈ Ioc 0 a, v t < 0) := by
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  let S : Set ℝ := Ici 0 ∩ P ⁻¹' Iic 0
  have hS_nonempty : S.Nonempty := by
    by_contra hS
    have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < P t :=
      lt_of_not_ge fun ht' => hS ⟨t, ht, ht'⟩
    have hv1 : v 1 < 0 := by
      rw [← hv0]
      have hAnti : StrictAntiOn v (Icc 0 1) :=
        oscillator_velocity_strictAntiOn hv fun t ht => hpos t ht.1.le
      exact hAnti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
    have hspeed : 0 < -v 1 := neg_pos.mpr hv1
    let T : ℝ := 1 + P 1 / (-v 1)
    have hT_sub : T - 1 = P 1 / (-v 1) := add_sub_cancel_left 1 _
    have hT : 1 < T := by
      apply sub_pos.mp
      rw [hT_sub]
      exact div_pos (hpos 1 zero_le_one) hspeed
    have hAnti : StrictAntiOn v (Icc 1 T) :=
      oscillator_velocity_strictAntiOn hv fun t ht => hpos t (zero_le_one.trans ht.1.le)
    obtain ⟨c, hc, hSlope⟩ :=
      exists_hasDerivAt_eq_slope P v hT hPc.continuousOn (fun t _ => hP t)
    have hvc : v c < v 1 := hAnti (left_mem_Icc.mpr hT.le) ⟨hc.1.le, hc.2.le⟩ hc.1
    rw [hSlope] at hvc
    have hbound := (div_lt_iff₀ (sub_pos.mpr hT)).mp hvc
    have hproduct : v 1 * (T - 1) = -P 1 := calc
      _ = -((-v 1) * (T - 1)) := by rw [neg_mul, neg_neg]
      _ = _ := by rw [hT_sub, mul_div_cancel₀ _ hspeed.ne']
    rw [hproduct, ← zero_sub (P 1)] at hbound
    exact (hpos T (zero_le_one.trans hT.le)).not_gt ((sub_lt_sub_iff_right _).mp hbound)
  have hS_closed : IsClosed S := isClosed_Ici.inter (isClosed_Iic.preimage hPc)
  have hS_bdd : BddBelow S := ⟨0, fun _ ht => ht.1⟩
  let a := sInf S
  have hleast : IsLeast S a := hS_closed.isLeast_csInf hS_nonempty hS_bdd
  have ha_nonneg : 0 ≤ a := hleast.1.1
  have ha_nonpos : P a ≤ 0 := hleast.1.2
  have ha_zero : P a = 0 := by
    obtain ⟨z, hz, hz_zero⟩ :=
      intermediate_value_Icc' ha_nonneg hPc.continuousOn (show 0 ∈ Icc (P a) (P 0) from
        ⟨ha_nonpos, hP0.le⟩)
    have haz : a ≤ z := hleast.2 ⟨hz.1, hz_zero.le⟩
    rwa [le_antisymm haz hz.2]
  have ha : 0 < a := ha_nonneg.lt_of_ne fun h => hP0.ne' (h ▸ ha_zero)
  have hpos : ∀ t ∈ Ico 0 a, 0 < P t := by
    intro t ht
    exact lt_of_not_ge fun ht' => ht.2.not_ge (hleast.2 ⟨ht.1, ht'⟩)
  refine ⟨a, ha, ha_zero, hpos, ?_⟩
  have hAnti : StrictAntiOn v (Icc 0 a) :=
    oscillator_velocity_strictAntiOn hv fun t ht => hpos t ⟨ht.1.le, ht.2⟩
  intro t ht
  rw [← hv0]
  exact hAnti (left_mem_Icc.mpr ha.le) ⟨ht.1.le, ht.2⟩ ht.1

end NLW
