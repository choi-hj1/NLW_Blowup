module

public import NLW.Radial.JoinedLinearDefsCloseOuter
public import NLW.Radial.JoinedLinearDefsSmoothOuter
public import NLW.Radial.JoinedLinearDefsSobolevBall
import all NLW.Radial.JoinedLinearDefsSobolevBall
import NLW.Radial.JoinedLinearBridgeTorus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The averaged perturbation on the outer interval

Proposition 5.3, steps 2 and 3 of the proof, and (5.37). The perturbation on the outer interval has
the form `Π_τ 𝒫 Π_τ`, where `𝒫` is assumed to be a local operator of order two supported in `1/4 ≤ κ
≤ 1.3 K` (`IsLocalOuter`). The estimates are for smooth joined fields. For a fixed width `0 < |τ| ≤
1/100` and a compact set of points with `|y| = 1`, the derivatives of order at most `k` of `Π_τ 𝒫
Π_τ F` on the set are bounded by `C` times the norm of the slots of order ten of the field; `C` may
depend on `τ`, `k` and the set. For `|τ| ≤ 1/100` and `|y| = 1` the values of `Π_τ 𝒫 Π_τ F` and `𝒫
F` differ by at most `C |τ|` times the norm of the slots of order `13`, with `C` independent of `τ`,
the field and the point.
-/

public section

open Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3

namespace JoinedParams

variable (q : JoinedParams)

/-- An operator of order two on periodic functions on the outer interval, supported in
`1/4 ≤ κ ≤ 1.3 K`. -/
structure IsLocalOuter (T : Smooth →ₗ[ℝ] Smooth) : Prop where
  periodic : ∀ u ∈ smallPeriodic, T u ∈ smallPeriodic
  support : ∀ (u : Smooth) (w : Outer), 1 + q.ε * w.1 < 1 / 4 ∨ 13 / 10 * q.K < 1 + q.ε * w.1 →
    (T u : Outer → ℝ) =ᶠ[𝓝 w] ((0 : Smooth) : Outer → ℝ)
  bound : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ smallPeriodic, ∀ w : Outer, 1 / 4 ≤ 1 + q.ε * w.1 →
    1 + q.ε * w.1 ≤ 13 / 10 * q.K → ‖w.2.2‖ = 1 → smallJet (joinedLinearPoint w) q.outerLetter k (T u) ≤
      C * smallJet (joinedLinearPoint w) q.outerLetter (k + 2) u

namespace IsLocalOuter

variable {q} {T T' : Smooth →ₗ[ℝ] Smooth}

theorem add (hT : q.IsLocalOuter T) (hT' : q.IsLocalOuter T') : q.IsLocalOuter (T + T') where
  periodic u hu := add_mem (hT.periodic u hu) (hT'.periodic u hu)
  support u w hw := by
    filter_upwards [hT.support u w hw, hT'.support u w hw] with v h₁ h₂
    change (T u : Outer → ℝ) v + (T' u : Outer → ℝ) v = 0
    rw [h₁, h₂]
    exact add_zero _
  bound k := by
    obtain ⟨C, hC, h⟩ := hT.bound k
    obtain ⟨C', hC', h'⟩ := hT'.bound k
    refine ⟨C + C', add_nonneg hC hC', fun u hu w h₁ h₂ h₃ => ?_⟩
    rw [add_mul]
    exact (smallJet_add_le _ _ _ _ _).trans (add_le_add (h u hu w h₁ h₂ h₃) (h' u hu w h₁ h₂ h₃))

theorem nsmul (hT : q.IsLocalOuter T) (n : ℕ) : q.IsLocalOuter (n • T) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact ⟨fun _ _ => zero_mem _, fun _ _ _ => .rfl, fun k => ⟨0, le_rfl, fun u _ w _ _ _ => by
      rw [zero_mul]
      exact (smallJet_zero _ _ _).le⟩⟩
  | succ n ih =>
    rw [succ_nsmul]
    exact ih.add hT

end IsLocalOuter

/-- The derivatives of the components are bounded by one more derivative. -/
private theorem outerFieldJet_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Outer) (u : Smooth),
    q.outerFieldJet k w u ≤ C * smallJet (joinedLinearPoint w) q.outerLetter (k + 1) u := by
  have hT (c : Option (Option (Option (Fin 3)))) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Outer) (u : Smooth),
      smallJet (joinedLinearPoint w) q.outerLetter k (q.outerComponent c u) ≤
        C * smallJet (joinedLinearPoint w) q.outerLetter (k + 1) u := by
    have hl (j : Option Letters) (w : Outer) (u : Smooth) := smallJet_field_le (joinedLinearPoint w)
      q.outerLetter k j u
    match c with
    | none => exact ⟨1, zero_le_one, fun w u => (smallJet_le_succ _ _ _ _).trans_eq (one_mul _).symm⟩
    | some none => exact ⟨1, zero_le_one, fun w u => (hl none w u).trans_eq (one_mul _).symm⟩
    | some (some none) =>
      refine ⟨|q.Ω.1| + |q.Ω.2|, by positivity, fun w u => ?_⟩
      rw [add_mul]
      refine (smallJet_add_le (joinedLinearPoint w) q.outerLetter k
        (q.Ω.1 • joinedSmoothLetter q.S (Sum.inl 0) u)
          (q.Ω.2 • joinedSmoothLetter q.S (Sum.inl 1) u)).trans ?_
      rw [smallJet_smul, smallJet_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hl (some (Sum.inl 0)) w u) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hl (some (Sum.inl 1)) w u) (abs_nonneg _))
    | some (some (some i)) =>
      exact ⟨1, zero_le_one, fun w u => (hl (some (Sum.inr i)) w u).trans_eq (one_mul _).symm⟩
  choose C hC h using hT
  refine ⟨∑ c, C c, sum_nonneg fun c _ => hC c, fun w u => ?_⟩
  rw [sum_mul]
  exact sum_le_sum fun c _ => h c w u

/-- An operator of order one relative to the components, with periodic values and support in
`1/4 ≤ κ ≤ 1.3 K`, is a local operator. -/
theorem isLocalOuter_of_tame {T : Smooth →ₗ[ℝ] Smooth} (hper : ∀ u ∈ smallPeriodic, T u ∈ smallPeriodic)
    (hsupp : ∀ (u : Smooth) (w : Outer), 1 + q.ε * w.1 < 1 / 4 ∨ 13 / 10 * q.K < 1 + q.ε * w.1 →
      (T u : Outer → ℝ) =ᶠ[𝓝 w] ((0 : Smooth) : Outer → ℝ))
    (h : ∀ Q : Set Outer, IsCompact Q → JoinedLinearTame Q q.outerLetter q.outerFieldJet 1 T) :
    q.IsLocalOuter T := by
  refine ⟨hper, hsupp, fun k => ?_⟩
  have hε := q.eps_pos
  let Q : Set Outer := Set.Icc ((1 / 4 - 1) / q.ε) ((13 / 10 * q.K - 1) / q.ε) ×ˢ smallCellSet
  obtain ⟨C, hC, h₁⟩ := h Q (isCompact_Icc.prod isCompact_smallCellSet) k
  obtain ⟨C', hC', h₂⟩ := q.outerFieldJet_le (k + 1)
  refine ⟨C * C', mul_nonneg hC hC', fun u hu w hw₁ hw₂ hw₃ => ?_⟩
  let Θ := joinedLinearTorusRep (joinedLinearTorusMk w.2.1)
  have hΘ := (joinedLinearTorusMk_rep (joinedLinearTorusMk w.2.1)).symm
  have hwQ : ((w.1, Θ, w.2.2) : Outer) ∈ Q := by
    refine ⟨⟨?_, ?_⟩, joinedLinearTorusRep_mem _, mem_sphere_zero_iff_norm.2 hw₃⟩
    · rw [div_le_iff₀ hε]
      linarith
    · rw [le_div_iff₀ hε]
      linarith
  have e₁ := q.outer_jet_periodic k (hper u hu) hΘ w.1 w.2.2
  have e₂ := q.outer_jet_periodic (k + 2) hu hΘ w.1 w.2.2
  change smallJet (joinedLinearPoint w) q.outerLetter k (T u) = _ at e₁
  change smallJet (joinedLinearPoint w) q.outerLetter (k + 2) u = _ at e₂
  rw [e₁, e₂, mul_assoc]
  exact (h₁ _ hwQ u).trans (mul_le_mul_of_nonneg_left (h₂ _ u) hC)

section Estimates

variable {q} {T : Smooth →ₗ[ℝ] Smooth}

private theorem region {x' x'' τ : ℝ} (hτ : |τ| ≤ 1 / 100) (h₁ : 1 / 4 ≤ 1 + q.ε * x')
    (h₂ : 1 + q.ε * x' ≤ 13 / 10 * q.K) (h : |x'' - x'| ≤ |τ|) :
    q.left + 1 ≤ x'' ∧ 1 + q.ε * x'' ≤ 29 / 20 * q.K := by
  have hε := q.eps_pos
  have hε₁ := q.eps_lt_one
  have hK := q.one_le_K
  have h₃ := abs_le.1 (h.trans hτ)
  have h₄ : q.ε * (x'' - x') ≤ 1 / 100 := by nlinarith [h₃.2]
  have h₅ : -(1 / 100) ≤ q.ε * (x'' - x') := by nlinarith [h₃.1]
  rw [mul_sub] at h₄ h₅
  constructor
  · rw [left, ← sub_nonneg]
    have h₆ : 0 ≤ q.ε * (x'' - (-3 * q.K / q.ε + 1)) := by
      rw [mul_sub, mul_add, mul_div_cancel₀ _ hε.ne']
      linarith
    exact (mul_nonneg_iff_of_pos_left hε).1 h₆
  · linarith

/-- For a fixed width `0 < |τ| ≤ 1/100`, on a compact set `Q` of points with `|y| = 1`, the derivatives
of order at most `k` of `Π_τ T Π_τ F` are bounded by `C` times the norm of the slots of order ten of
the field; `C` may depend on `τ`, `k` and `Q`. -/
theorem IsLocalOuter.exists_average_jet_le (hT : q.IsLocalOuter T) (i₀ : Option UnitSphere) {τ : ℝ}
    (hτ : τ ≠ 0) (hτ₁ : |τ| ≤ 1 / 100) {Q : Set Outer} (hQ : IsCompact Q)
    (hQ' : ∀ w ∈ Q, ‖w.2.2‖ = 1) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : q.fieldSpace), ∀ w ∈ Q,
      smallJet (joinedLinearPoint w) q.outerLetter k (joinedLinearOuterAverage q.S τ
        (T (joinedLinearOuterAverage q.S τ (z : Ball × Smooth).2))) ≤ C * ‖q.fieldJet 10 i₀ z‖ := by
  have hτ₂ : |τ| ≤ 1 := hτ₁.trans (by norm_num)
  have hl : (fun j : Option Letters => (j.elim joinedSmoothRadial (joinedSmoothLetter q.S) :
      Derivation ℝ Smooth Smooth)) = q.outerLetter := q.outerLetter_eq.symm
  have hfam (p : Outer) (hp : p ∈ joinedLinearOuterParameters) (w : Outer) :
      |(joinedLinearOuterFamily q.S τ (p, w)).1 - w.1| ≤ |τ| ∧
        ‖(joinedLinearOuterFamily q.S τ (p, w)).2.2‖ = ‖w.2.2‖ := by
    refine ⟨?_, norm_joinedLinearCayley _ _ _⟩
    change |w.1 + τ * p.1 - w.1| ≤ |τ|
    rw [add_sub_cancel_left, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 hp.1)
  let Q' : Set Outer := (fun p : Outer × Outer => joinedLinearOuterFamily q.S τ p) ''
    (joinedLinearOuterParameters ×ˢ Q)
  have hQc : IsCompact Q' := (isCompact_joinedLinearOuterParameters.prod hQ).image
    (contDiff_joinedLinearOuterFamily q.S τ).continuous
  obtain ⟨C₁, hC₁, h₁⟩ := exists_joinedLinearOuterAverage_jet_le q.S_pos hτ hτ₂ hQ k
  obtain ⟨C₂, hC₂, h₂⟩ := hT.bound 0
  obtain ⟨C₃, hC₃, h₃⟩ := exists_joinedLinearOuterAverage_jet_le q.S_pos hτ hτ₂ hQc 2
  obtain ⟨C₄, hC₄, h₄⟩ := q.exists_field_outer_jet_le i₀ 0
  rw [hl] at h₁ h₃
  refine ⟨C₁ * (C₂ * (C₃ * C₄)), by positivity, fun z w hw => ?_⟩
  set X := ‖q.fieldJet 10 i₀ z‖ with hX
  have hX₀ : 0 ≤ X := norm_nonneg _
  rw [mul_assoc]
  refine h₁ _ w hw _ (by positivity) fun p hp => ?_
  set w' := joinedLinearOuterFamily q.S τ (p, w) with hw'
  have hn : ‖w'.2.2‖ = 1 := (hfam p hp w).2.trans (hQ' w hw)
  have hF : joinedLinearOuterAverage q.S τ (z : Ball × Smooth).2 ∈ smallPeriodic :=
    joinedLinearOuterAverage_periodic q.S z.2.2.1
  by_cases hκ : 1 + q.ε * w'.1 < 1 / 4 ∨ 13 / 10 * q.K < 1 + q.ε * w'.1
  · have h := (hT.support (joinedLinearOuterAverage q.S τ (z : Ball × Smooth).2) w' hκ).self_of_nhds
    rw [h]
    change |(0 : ℝ)| ≤ _
    rw [abs_zero]
    positivity
  · obtain ⟨hκ₁, hκ₂⟩ := not_or.1 hκ
    refine (h₂ _ hF w' (not_lt.1 hκ₁) (not_lt.1 hκ₂) hn).trans ?_
    rw [mul_assoc C₂, mul_assoc C₃]
    refine mul_le_mul_of_nonneg_left (h₃ _ w' ⟨(p, w), ⟨hp, hw⟩, rfl⟩ _ (by positivity)
      fun p' hp' => ?_) hC₂
    obtain ⟨h₅, h₆⟩ := hfam p' hp' w'
    obtain ⟨h₇, h₈⟩ := region hτ₁ (not_lt.1 hκ₁) (not_lt.1 hκ₂) h₅
    exact h₄ z _ h₇ h₈ (h₆.trans hn)

/-- For `|τ| ≤ 1/100`, at the points with `|y| = 1`, the difference of the values of `Π_τ T Π_τ F` and
`T F` is at most `C |τ|` times the norm of the slots of order `13`, with `C` independent of `τ`, the
field and the point. -/
theorem IsLocalOuter.exists_average_sub_le (hT : q.IsLocalOuter T) (i₀ : Option UnitSphere) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : q.fieldSpace) (τ : ℝ), |τ| ≤ 1 / 100 → ∀ w : Outer, ‖w.2.2‖ = 1 →
      |(joinedLinearOuterAverage q.S τ (T (joinedLinearOuterAverage q.S τ (z : Ball × Smooth).2)) :
        Outer → ℝ) w - (T (z : Ball × Smooth).2 : Outer → ℝ) w| ≤ C * |τ| * ‖q.fieldJet 13 i₀ z‖ := by
  obtain ⟨C₁, hC₁, h₁⟩ := hT.bound 0
  obtain ⟨C₂, hC₂, h₂⟩ := hT.bound 1
  obtain ⟨C₃, hC₃, h₃⟩ := q.exists_field_outer_jet_le i₀ 3
  set N : ℝ := (1 + ((Fintype.card (Option Letters) : ℕ) : ℝ)) ^ 2 with hN
  refine ⟨C₁ * (N * 5 * C₃) + 5 * (C₂ * C₃), by positivity, fun z τ hτ w hw => ?_⟩
  set F := (z : Ball × Smooth).2 with hF
  set X := ‖q.fieldJet 13 i₀ z‖ with hX
  have hX₀ : 0 ≤ X := norm_nonneg _
  have hFp : F ∈ smallPeriodic := z.2.2.1
  have hsplit : joinedLinearOuterAverage q.S τ (T (joinedLinearOuterAverage q.S τ F)) - T F =
      joinedLinearOuterAverage q.S τ (T (joinedLinearOuterAverage q.S τ F - F)) +
        (joinedLinearOuterAverage q.S τ (T F) - T F) := by
    rw [map_sub, map_sub]
    abel
  have hval : (joinedLinearOuterAverage q.S τ (T (joinedLinearOuterAverage q.S τ F)) : Outer → ℝ) w -
      (T F : Outer → ℝ) w = (joinedLinearOuterAverage q.S τ
        (T (joinedLinearOuterAverage q.S τ F - F)) : Outer → ℝ) w +
          ((joinedLinearOuterAverage q.S τ (T F) - T F : Smooth) : Outer → ℝ) w :=
    congrArg (fun u : Smooth => (u : Outer → ℝ) w) hsplit
  rw [hval]
  have hfar {k : ℕ} {u : Smooth} {w' : Outer} (h : 1 + q.ε * w'.1 < 1 / 4 ∨
      13 / 10 * q.K < 1 + q.ε * w'.1) : smallJet (joinedLinearPoint w') q.outerLetter k (T u) = 0 := by
    rw [joinedLinearJet_congr _ k (hT.support u w' h), smallJet_zero]
  have e₁ : |(joinedLinearOuterAverage q.S τ (T (joinedLinearOuterAverage q.S τ F - F)) :
      Outer → ℝ) w| ≤ C₁ * (N * 5 * C₃) * |τ| * X := by
    refine abs_joinedLinearOuterAverage_le (x := w.1) q.S (fun w' _ hw₂ => ?_) (y := w.2) hw
    change smallJet (joinedLinearPoint w') q.outerLetter 0 _ ≤ _
    by_cases hκ : 1 + q.ε * w'.1 < 1 / 4 ∨ 13 / 10 * q.K < 1 + q.ε * w'.1
    · rw [hfar hκ]
      positivity
    · obtain ⟨hκ₁, hκ₂⟩ := not_or.1 hκ
      refine (h₁ _ (sub_mem (joinedLinearOuterAverage_periodic q.S hFp) hFp) w' (not_lt.1 hκ₁)
        (not_lt.1 hκ₂) hw₂).trans ?_
      have h := q.outerAverage_sub_jet_le 2 (u := F) (x := w'.1) (B := C₃ * X) (τ := τ)
        (fun w'' h₅ h₆ => by
          obtain ⟨h₇, h₈⟩ := region hτ (not_lt.1 hκ₁) (not_lt.1 hκ₂) h₅
          exact h₃ z w'' h₇ h₈ h₆) (y := w'.2) hw₂
      refine (mul_le_mul_of_nonneg_left h hC₁).trans_eq ?_
      rw [hN]
      ring
  have e₂ : |((joinedLinearOuterAverage q.S τ (T F) - T F : Smooth) : Outer → ℝ) w| ≤
      5 * (C₂ * C₃) * |τ| * X := by
    have h := q.outerAverage_sub_jet_le 0 (u := T F) (x := w.1) (B := C₂ * (C₃ * X)) (τ := τ)
      (fun w' _ hw₂ => ?_) (y := w.2) hw
    · rw [pow_zero, one_mul] at h
      refine le_trans h (le_of_eq ?_)
      ring
    · by_cases hκ : 1 + q.ε * w'.1 < 1 / 4 ∨ 13 / 10 * q.K < 1 + q.ε * w'.1
      · rw [hfar hκ]
        positivity
      · obtain ⟨hκ₁, hκ₂⟩ := not_or.1 hκ
        obtain ⟨h₇, h₈⟩ := region hτ (x'' := w'.1) (not_lt.1 hκ₁) (not_lt.1 hκ₂) (by simp)
        exact (h₂ F hFp w' (not_lt.1 hκ₁) (not_lt.1 hκ₂) hw₂).trans
          (mul_le_mul_of_nonneg_left (h₃ z w' h₇ h₈ hw₂) hC₂)
  refine (abs_add_le _ _).trans ((add_le_add e₁ e₂).trans_eq ?_)
  ring

end Estimates

end JoinedParams

end NLW
