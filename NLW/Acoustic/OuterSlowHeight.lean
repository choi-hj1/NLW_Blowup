module

public import NLW.Acoustic.OuterSlowSolution
public import NLW.Angular.RoundSlowPacketComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow solution in the radial variable

Lemma 4.7 (Section 4.5) as a function of `κ = 1 + ε² c₀ - s`. The potential satisfies `R = 2 G_κ`
and (3.16) (Section 3.3) without torus derivatives, `(κ - 1 / R) R_κ + Δ_y G / 2 + 2 ε² ℓ = 0`. The
main results assume the bounds `OuterSlowBounds`. `OuterSlowBounds.radial_sign`: the two bounds for
`R_s` give the sign `R_κ ≤ -c ε²` of (2.10) (Section 6.4) and a lower bound of `R_κ`.
`OuterSlowBounds.coefficient_le`: the weighted estimate (6.9) of the time coefficient.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

variable {ε Γ c₀ ℓ C R₀ J a b : ℝ} {k n : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ}
  {V P : ℝ × Space → ℝ}

/-- (3.16) for the slow solution in the radial variable, with the exact round Laplacian and
one-sided derivatives at the ends of the interval. -/
private theorem OuterSlowSolution.radial_equation (h : OuterSlowSolution ε c₀ ℓ J a b k D Ri Gi V P)
    {κ : ℝ} (hκ : roundSlowPacketTime ε c₀ κ ∈ Icc a b) {y : UnitSphere} (hy : y ∈ D) :
    HasDerivWithinAt (fun x => P (roundSlowPacketTime ε c₀ x, (y : Space)))
      (V (roundSlowPacketTime ε c₀ κ, (y : Space)) / 2) (roundSlowPacketTime ε c₀ ⁻¹' Icc a b) κ ∧
    ∃ q : ℝ, HasDerivWithinAt (fun x => V (roundSlowPacketTime ε c₀ x, (y : Space))) q
        (roundSlowPacketTime ε c₀ ⁻¹' Icc a b) κ ∧
      (κ - 1 / V (roundSlowPacketTime ε c₀ κ, (y : Space))) * q +
        (J ^ 2)⁻¹ * sphereLaplacian (fun z => P (roundSlowPacketTime ε c₀ κ, (z : Space))) y / 2 +
          2 * (ε ^ 2 * ℓ) = 0 := by
  obtain ⟨q, hq, he⟩ := h.equation _ hκ y hy
  refine ⟨?_, -q, hasDerivWithinAt_roundSlowPacket_radial hq, ?_⟩
  · refine (hasDerivWithinAt_roundSlowPacket_radial (h.potential_rate _ hκ y hy)).congr_deriv ?_
    ring
  · have hA : κ - 1 / V (roundSlowPacketTime ε c₀ κ, (y : Space)) =
        -outgoingSlowA ε c₀ (roundSlowPacketTime ε c₀ κ)
          (V (roundSlowPacketTime ε c₀ κ, (y : Space))) := by
      unfold outgoingSlowA roundSlowPacketTime
      ring
    rw [hA]
    linear_combination he

/-- The sign of (2.10), assuming `OuterSlowBounds` with `ε > 0`, `Γ > 0`, `R₀ > 0`, `a = ε² R₀` and
a slow time at most `3 / 2`: a one-sided radial derivative of the velocity on the disk is at most
`-(Γ / 6) ε²` and at least `-(9 Γ / 4) / R₀`. -/
theorem OuterSlowBounds.radial_sign (h : OuterSlowBounds ε Γ c₀ C R₀ J a b n D V P)
    (hΓ : 0 < Γ) (hR₀ : 0 < R₀) (hε : 0 < ε) (ha : a = ε ^ 2 * R₀)
    {κ : ℝ} (hκ : roundSlowPacketTime ε c₀ κ ∈ Icc a b) (hκ' : roundSlowPacketTime ε c₀ κ ≤ 3 / 2) {y : UnitSphere} (hy : y ∈ D) {q : ℝ}
    (hq : HasDerivWithinAt (fun x => V (roundSlowPacketTime ε c₀ x, (y : Space))) q
      (roundSlowPacketTime ε c₀ ⁻¹' Icc a b) κ) :
    q ≤ -(Γ / 6) * ε ^ 2 ∧ -(9 * Γ / 4) / R₀ ≤ q := by
  set s := roundSlowPacketTime ε c₀ κ with hs
  have hinv (x : ℝ) : roundSlowPacketTime ε c₀ (roundSlowPacketTime ε c₀ x) = x := by
    unfold roundSlowPacketTime
    ring
  have hd : HasDerivWithinAt (roundSlowPacketTime ε c₀) (-1) (Icc a b) s :=
    ((hasDerivAt_id s).const_sub (1 + ε ^ 2 * c₀)).hasDerivWithinAt
  have hq' : HasDerivWithinAt (fun t => V (t, (y : Space))) (-q) (Icc a b) s := by
    have hsκ : roundSlowPacketTime ε c₀ s = κ := hinv κ
    have hc := HasDerivWithinAt.comp s (h := roundSlowPacketTime ε c₀) (hsκ.symm ▸ hq) hd
      (fun t ht => show roundSlowPacketTime ε c₀ (roundSlowPacketTime ε c₀ t) ∈ Icc a b by
        rwa [hinv])
    simpa only [Function.comp_def, hinv, mul_neg, mul_one] using hc
  have ha₀ : 0 < a := ha ▸ mul_pos (sq_pos_of_pos hε) hR₀
  have hspos : 0 < s := ha₀.trans_le hκ.1
  obtain ⟨hlo, hhi⟩ := h.rate s hκ y hy (-q) hq'
  constructor
  · have h₁ := div_le_div_of_nonneg_left (show 0 ≤ Γ / 4 * ε ^ 2 by positivity) hspos
      hκ'
    linarith only [h₁, hlo]
  · have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 9 * Γ / 4 * ε ^ 2 by positivity) ha₀ hκ.1
    have h₂ : 9 * Γ / 4 * ε ^ 2 / a = 9 * Γ / 4 / R₀ := by
      rw [ha]
      field_simp
    have h₃ : -(9 * Γ / 4) / R₀ = -(9 * Γ / 4 / R₀) := neg_div _ _
    linarith only [h₁, h₂, h₃, hhi]

/-- (6.9) for the time coefficient on the slow disks, assuming `OuterSlowBounds` with `C ≥ 0`, `0 <
ε ≤ 1` and `ε² ≤ a`: with weights `ε ^ (1 / 2)` for each rotation divided by `J` and `ε ^ (9 / 4)`
for each time derivative, the mixed derivatives of order between `1` and `n` are at most `(C + 1) ε
^ (9 / 4)`. The rotations of Section 6.2 are divided by `J / ε` and have one more factor `ε`. -/
theorem OuterSlowBounds.coefficient_le (h : OuterSlowBounds ε Γ c₀ C R₀ J a b n D V P)
    (hC : 0 ≤ C) (hε : 0 < ε) (hε₁ : ε ≤ 1) (ha : ε ^ 2 ≤ a) {j : ℕ} {w : Word}
    (hp : 0 < j + w.length) (hn : j + w.length ≤ n) {t : ℝ} (ht : t ∈ Icc a b) {y : UnitSphere}
    (hy : y ∈ D) :
    ε ^ (9 / 4 * j + 1 / 2 * w.length : ℝ) *
      |iteratedDerivWithin j (fun s => scaledSphereWord J w
        (fun z => outgoingSlowA ε c₀ s (V (s, (z : Space)))) y) (Icc a b) t| ≤
      (C + 1) * ε ^ (9 / 4 : ℝ) := by
  have hεt : ε ^ 2 ≤ t := ha.trans ht.1
  have htpos : 0 < t := (sq_pos_of_pos hε).trans_le hεt
  have hpow {x z : ℝ} (hxz : x ≤ z) : ε ^ z ≤ ε ^ x := Real.rpow_le_rpow_of_exponent_ge hε hε₁ hxz
  have hcount : (1 : ℝ) ≤ j + w.length := by exact_mod_cast hp
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hw₀ : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  let u : ℝ := if w.isEmpty ∧ j = 1 then 1 else 0
  have hu : ε ^ (9 / 4 * j + 1 / 2 * w.length : ℝ) * |u| ≤ ε ^ (9 / 4 : ℝ) := by
    by_cases hc : w.isEmpty ∧ j = 1
    · simp only [u, ite_eq_left hc, abs_one, mul_one]
      refine hpow ?_
      rw [hc.2, Nat.cast_one]
      linarith only [hw₀]
    · simp only [u, ite_eq_right hc, abs_zero, mul_zero]
      positivity
  have hmain : ε ^ (9 / 4 * j + 1 / 2 * w.length : ℝ) * (C * ε ^ 2 / t ^ j) ≤
      C * ε ^ (9 / 4 : ℝ) := by
    have h₁ : C * ε ^ 2 / t ^ j ≤ C * ε ^ 2 / (ε ^ 2) ^ j :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos (sq_pos_of_pos hε) j)
        (pow_le_pow_left₀ (sq_nonneg ε) hεt j)
    have h₂ : C * ε ^ 2 / (ε ^ 2) ^ j = C * ε ^ (2 - 2 * j : ℝ) := by
      rw [Real.rpow_sub hε, Real.rpow_mul hε.le, Real.rpow_two, Real.rpow_natCast, mul_div_assoc]
    calc
      _ ≤ ε ^ (9 / 4 * j + 1 / 2 * w.length : ℝ) * (C * ε ^ (2 - 2 * j : ℝ)) :=
        mul_le_mul_of_nonneg_left (h₁.trans_eq h₂) (Real.rpow_nonneg hε.le _)
      _ = C * ε ^ (9 / 4 * j + 1 / 2 * w.length + (2 - 2 * j) : ℝ) := by
        rw [Real.rpow_add hε (9 / 4 * j + 1 / 2 * w.length) (2 - 2 * j)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (by linarith only [hcount, hw₀])) hC
  have habs := h.mass_mixed_le j w hp hn t ht y hy
  set x := iteratedDerivWithin j (fun s => scaledSphereWord J w
    (fun z => outgoingSlowA ε c₀ s (V (s, (z : Space)))) y) (Icc a b) t
  have hx : |x| ≤ C * ε ^ 2 / t ^ j + |u| := by
    have := abs_add_le (x - u) u
    rw [sub_add_cancel] at this
    exact this.trans (add_le_add habs le_rfl)
  calc
    _ ≤ ε ^ (9 / 4 * j + 1 / 2 * w.length : ℝ) * (C * ε ^ 2 / t ^ j + |u|) :=
      mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hε.le _)
    _ ≤ C * ε ^ (9 / 4 : ℝ) + ε ^ (9 / 4 : ℝ) := by
      rw [mul_add]
      exact add_le_add hmain hu
    _ = _ := by ring

end NLW
