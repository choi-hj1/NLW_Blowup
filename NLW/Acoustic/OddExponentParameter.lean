module

public import NLW.Radial.ScaleLimit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Prescribing the odd exponent in the radial scaling

The real exponent in (2.5) has an inverse for large targets. Taking an odd natural target gives the
rounding bound used for the acoustic seed.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The number `1 + 2 L e^{1/ε}` in (2.5) for an arbitrary real `ε`, without the condition that it
is an odd integer. -/
noncomputable def oddExponentParameter (ℓ ε : ℝ) : ℝ :=
  1 + 2 * (ε ^ 2 * ℓ) * Real.exp (1 / ε)

private theorem hasDerivAt_oddExponentParameter (ℓ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (oddExponentParameter ℓ)
      (2 * ℓ * (2 * ε - 1) * Real.exp (1 / ε)) ε := by
  have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ε) ε := by
    convert hasDerivAt_pow 2 ε using 1 <;> norm_num
  have hexp := (hasDerivAt_inv hε.ne').exp
  have h := (((hpow.mul_const ℓ).const_mul 2).fun_mul hexp).const_add (1 : ℝ)
  have hvalue :
      2 * (2 * ε * ℓ) * Real.exp ε⁻¹ +
          2 * (ε ^ 2 * ℓ) * (Real.exp ε⁻¹ * -(ε ^ 2)⁻¹) =
        2 * ℓ * (2 * ε - 1) * Real.exp ε⁻¹ := by
    field_simp [hε.ne'] <;> ring
  rw [hvalue] at h
  unfold oddExponentParameter
  simp only [one_div]
  exact h

/-- The real exponent is continuous at every positive scale. -/
theorem continuousOn_oddExponentParameter (ℓ : ℝ) :
    ContinuousOn (oddExponentParameter ℓ) (Ioi 0) := by
  intro ε hε
  exact (hasDerivAt_oddExponentParameter ℓ hε).continuousAt.continuousWithinAt

/-- The real exponent is strictly decreasing below the critical scale `1/2`. -/
theorem strictAntiOn_oddExponentParameter {ℓ : ℝ} (hℓ : 0 < ℓ) :
    StrictAntiOn (oddExponentParameter ℓ) (Ioo 0 (1 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    ((continuousOn_oddExponentParameter ℓ).mono fun _ h => h.1)
  intro ε hε
  rw [interior_Ioo] at hε
  rw [(hasDerivAt_oddExponentParameter ℓ hε.1).deriv]
  have hneg : 2 * ε - 1 < 0 := by linarith only [hε.2]
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg)
    (Real.exp_pos _)

/-- The real exponent tends to infinity as the positive scale tends to zero. -/
theorem tendsto_oddExponentParameter_at_zero_right {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (oddExponentParameter ℓ) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun P => ?_
  filter_upwards [(tendsto_pow_mul_exp_inv_at_zero_right hℓ 2).eventually_ge_atTop
    ((P - 1) / 2)] with ε hε
  unfold oddExponentParameter
  rw [mul_assoc]
  linarith only [hε]

/-- Section 2.1, (2.5): each real target above the value at the cutoff has a unique scale below the
cutoff. -/
theorem existsUnique_oddExponentParameter_eq {ℓ ε₀ P : ℝ}
    (hℓ : 0 < ℓ) (hε₀ : 0 < ε₀) (hhalf : ε₀ ≤ 1 / 2)
    (hP : oddExponentParameter ℓ ε₀ < P) :
    ∃! ε : ℝ, ε ∈ Ioo 0 ε₀ ∧ oddExponentParameter ℓ ε = P := by
  have hlarge : ∀ᶠ x : ℝ in 𝓝[>] 0, P < oddExponentParameter ℓ x :=
    (tendsto_oddExponentParameter_at_zero_right hℓ).eventually_gt_atTop P
  obtain ⟨δ, hδ, hδlarge⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hlarge
  obtain ⟨a, ha, hab⟩ := exists_between (lt_min hδ hε₀)
  have haδ : a < δ := hab.trans_le (min_le_left _ _)
  have haε₀ : a < ε₀ := hab.trans_le (min_le_right _ _)
  have hc : ContinuousOn (oddExponentParameter ℓ) (Icc a ε₀) :=
    (continuousOn_oddExponentParameter ℓ).mono fun _ hx => ha.trans_le hx.1
  have htarget : P ∈ Icc (oddExponentParameter ℓ ε₀) (oddExponentParameter ℓ a) :=
    ⟨hP.le, (hδlarge ⟨ha, haδ⟩).le⟩
  obtain ⟨ε, hε, heq⟩ := intermediate_value_Icc' haε₀.le hc htarget
  have hlt : ε < ε₀ := by
    refine lt_of_le_of_ne hε.2 ?_
    intro he
    rw [he] at heq
    exact hP.ne heq
  have hmem : ε ∈ Ioo 0 ε₀ := ⟨ha.trans_le hε.1, hlt⟩
  refine ⟨ε, ⟨hmem, heq⟩, ?_⟩
  intro x hx
  exact (strictAntiOn_oddExponentParameter hℓ).injOn
    ⟨hx.1.1, hx.1.2.trans_le hhalf⟩
    ⟨hmem.1, hmem.2.trans_le hhalf⟩ (hx.2.trans heq.symm)

/-- The inverse scale from (2.5) tends to zero from the right as the real target tends to infinity.
-/
theorem exists_oddExponentParameter_inverse_tendsto {ℓ ε₀ : ℝ}
    (hℓ : 0 < ℓ) (hε₀ : 0 < ε₀) (hhalf : ε₀ ≤ 1 / 2) :
    ∃ ε : ℝ → ℝ,
      (∀ P > oddExponentParameter ℓ ε₀,
        ε P ∈ Ioo 0 ε₀ ∧ oddExponentParameter ℓ (ε P) = P) ∧
      Tendsto ε atTop (𝓝[>] 0) := by
  classical
  have hex (P : ℝ) : ∃ x : ℝ, oddExponentParameter ℓ ε₀ < P →
      x ∈ Ioo 0 ε₀ ∧ oddExponentParameter ℓ x = P := by
    by_cases hP : oddExponentParameter ℓ ε₀ < P
    · obtain ⟨x, hx⟩ := (existsUnique_oddExponentParameter_eq hℓ hε₀ hhalf hP).exists
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun hp => (hP hp).elim⟩
  let ε : ℝ → ℝ := fun P => Classical.choose (hex P)
  have hs (P : ℝ) (hP : oddExponentParameter ℓ ε₀ < P) :
      ε P ∈ Ioo 0 ε₀ ∧ oddExponentParameter ℓ (ε P) = P :=
    Classical.choose_spec (hex P) hP
  refine ⟨ε, hs, (nhdsGT_basis (0 : ℝ)).tendsto_right_iff.mpr ?_⟩
  intro δ hδ
  obtain ⟨b, hb, hblt⟩ := exists_between (lt_min hδ hε₀)
  have hbδ : b < δ := hblt.trans_le (min_le_left _ _)
  have hbε₀ : b < ε₀ := hblt.trans_le (min_le_right _ _)
  filter_upwards [eventually_gt_atTop (max (oddExponentParameter ℓ ε₀)
    (oddExponentParameter ℓ b))] with P hP
  obtain ⟨hmem, heq⟩ := hs P ((le_max_left _ _).trans_lt hP)
  have hPb : oddExponentParameter ℓ b < P := (le_max_right _ _).trans_lt hP
  have hεb : ε P < b := by
    apply lt_of_not_ge
    intro hge
    have hle := (strictAntiOn_oddExponentParameter hℓ).antitoneOn
      ⟨hb, hbε₀.trans_le hhalf⟩ ⟨hmem.1, hmem.2.trans_le hhalf⟩ hge
    rw [heq] at hle
    exact (not_le_of_gt hPb) hle
  exact ⟨hmem.1, hεb.trans hbδ⟩

/-- Section 2.1, (2.5): all sufficiently large prescribed odd exponents are realized below any
positive cutoff. Exact equality gives the rounding bound of
`eventually_exists_graphTrialSeedBackground`. -/
theorem exists_threshold_oddExponentParameter_eq {ℓ ε₀ : ℝ}
    (hℓ : 0 < ℓ) (hε₀ : 0 < ε₀) :
    ∃ N : ℕ, ∀ p : ℕ, N ≤ p → Odd p → 5 < p ∧
      ∃ ε : ℝ, ε ∈ Ioo 0 ε₀ ∧ oddExponentParameter ℓ ε = (p : ℝ) ∧
        |(p : ℝ) - (1 + 2 * (ε ^ 2 * ℓ) * Real.exp (1 / ε))| ≤ 1 := by
  let b : ℝ := min ε₀ (1 / 2)
  have hb : 0 < b := lt_min hε₀ (by norm_num)
  have hbhalf : b ≤ 1 / 2 := min_le_right _ _
  have hbε₀ : b ≤ ε₀ := min_le_left _ _
  obtain ⟨n, hn⟩ := exists_nat_gt (oddExponentParameter ℓ b)
  refine ⟨max 6 n, ?_⟩
  intro p hp _hpOdd
  have hp₆ : 6 ≤ p := (le_max_left _ _).trans hp
  have hnp : n ≤ p := (le_max_right _ _).trans hp
  have hnp' : (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hnp
  obtain ⟨ε, hmem, heq⟩ :=
    (existsUnique_oddExponentParameter_eq hℓ hb hbhalf (hn.trans_le hnp')).exists
  refine ⟨(show 5 < (6 : ℕ) by decide).trans_le hp₆,
    ε, ⟨hmem.1, hmem.2.trans_le hbε₀⟩, heq, ?_⟩
  change |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1
  rw [heq, sub_self, abs_zero]
  exact zero_le_one

end NLW
