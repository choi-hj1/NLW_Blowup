module

public import NLW.Angular.InwardSequence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import NLW.Angular.MixedLaplacian
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spherical trace of a finite inward history

At matching time one, the stage-zero background contributes exactly. The
higher completed backgrounds give a uniformly bounded rotation-word error.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW.InwardSequenceStage

noncomputable section

variable {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
variable {P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u)}
variable {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
variable {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
variable {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}

/-- The completed history retains the supplied first background as an entire
ambient representative, so its trace and all its rotation words are preserved. -/
theorem History.slow_zero_eq_initial
    (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    {F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a}
    {H₀ : ι → InwardSmoothBackground a}
    (hinit : S 0 = initial P p F₁ F₂ H₀) (u : ι) :
    (S M).slow u 0 = H₀ u := by
  rw [(hist.agree_completed P (Nat.zero_le M) le_rfl).2 u 0 le_rfl, hinit]
  exact initial_slow_zero P p F₁ F₂ H₀ u

private theorem contDiff_matching_slice (ha : a ≤ 1) (H : InwardSmoothBackground a) :
    ContDiff ℝ ∞ (fun x : Space ↦ H.value (1, x)) :=
  H.smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun x ↦ ⟨ha, mem_univ x⟩)

private theorem weighted_background_power_le {ε L : ℝ} (hε : 0 ≤ ε)
    (hsmall : ε * L ^ 8 ≤ 1) (k : ℕ) :
    ε ^ (k + 1 + 2) * L ^ (8 * (k + 1) + 2) ≤ ε ^ 3 * L ^ 10 := by
  have hfactor : ε ^ (k + 1 + 2) * L ^ (8 * (k + 1) + 2) =
      (ε ^ 3 * L ^ 10) * (ε * L ^ 8) ^ k := by
    rw [show k + 1 + 2 = 3 + k by omega,
      show 8 * (k + 1) + 2 = 10 + 8 * k by omega,
      pow_add ε 3 k, pow_add L 10 (8 * k), pow_mul L 8 k, mul_pow]
    ring
  rw [hfactor]
  exact mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) hsmall)

/-- At time one, rotation words of the weighted background sum differ from the
exact stage-zero contribution by at most M * C * ε³ * D₁¹⁰. The constant
comes from the final stage's slow jet bound and is uniform in the packet family
and in the allowed weights ε. -/
theorem History.exists_abs_scaledSphereWord_trace_sub_le
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) (ha : a ≤ 1) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (u : ι) (ε : ℝ), 0 ≤ ε → ε * D₁ u ^ 8 ≤ 1 →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦
          (∑ m ∈ Finset.range (M + 1), ε ^ (m + 2) * ((S M).slow u m).value (1, x)) -
          ε ^ 2 * ((S 0).slow u 0).value (1, x)) y| ≤
          (M : ℝ) * C * ε ^ 3 * D₁ u ^ 10 := by
  obtain ⟨C, hC, hjet⟩ := (hist.bounds M le_rfl).slow_jets n 0
  refine ⟨C, hC, ?_⟩
  intro u ε hε hsmall w hw y
  let H (m : ℕ) (x : Space) := ((S M).slow u m).value (1, x)
  let F (k : ℕ) (x : Space) := ε ^ (k + 1 + 2) * H (k + 1) x
  have hH (m : ℕ) : ContDiff ℝ ∞ (H m) := contDiff_matching_slice ha ((S M).slow u m)
  have hF (k : ℕ) : ContDiff ℝ ∞ (F k) := contDiff_const.mul (hH (k + 1))
  have hzero := (hist.agree_completed P (Nat.zero_le M) le_rfl).2 u 0 le_rfl
  have hsplit : (fun x : UnitSphere ↦
      (∑ m ∈ Finset.range (M + 1), ε ^ (m + 2) * H m x) -
        ε ^ 2 * ((S 0).slow u 0).value (1, x)) =
      (fun x : UnitSphere ↦ ∑ k ∈ Finset.range M, F k x) := by
    funext x
    rw [← hzero, Finset.sum_range_succ']
    change (∑ k ∈ Finset.range M, F k x) + ε ^ 2 * H 0 x -
      ε ^ 2 * H 0 x = _
    exact add_sub_cancel_right _ _
  change |scaledSphereWord (J u) w (fun x ↦
    (∑ m ∈ Finset.range (M + 1), ε ^ (m + 2) * H m x) -
      ε ^ 2 * ((S 0).slow u 0).value (1, x)) y| ≤ _
  rw [hsplit, scaledSphereWord_restrict (J u) w (ContDiff.sum (fun k _ ↦ hF k)),
    scaledAngularWord_finset_sum (Finset.range M) (J u) w (fun k _ ↦ hF k)]
  have hterm (k : ℕ) (hk : k ∈ Finset.range M) :
      |scaledAngularWord (J u) w (F k) y| ≤ C * (ε ^ 3 * D₁ u ^ 10) := by
    have hm : k + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hj : |scaledSphereWord (J u) w (fun x ↦ H (k + 1) x) y| ≤
        C * D₁ u ^ (8 * (k + 1) + 2) := by
      simpa only [H, iteratedDerivWithin_zero, pow_zero, div_one] using
        hjet u (k + 1) hm 0 w (by simpa only [Nat.zero_add] using hw) 1 ha y
    rw [show F k = (fun x ↦ ε ^ (k + 1 + 2) * H (k + 1) x) from rfl,
      scaledAngularWord_const_mul (J u) _ w (hH (k + 1)), abs_mul,
      abs_of_nonneg (pow_nonneg hε _)]
    rw [scaledSphereWord_restrict (J u) w (hH (k + 1))] at hj
    calc
      _ ≤ ε ^ (k + 1 + 2) * (C * D₁ u ^ (8 * (k + 1) + 2)) :=
        mul_le_mul_of_nonneg_left hj (pow_nonneg hε _)
      _ = C * (ε ^ (k + 1 + 2) * D₁ u ^ (8 * (k + 1) + 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (weighted_background_power_le hε hsmall k) hC
  calc
    _ ≤ ∑ k ∈ Finset.range M, |scaledAngularWord (J u) w (F k) y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range M, C * (ε ^ 3 * D₁ u ^ 10) := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- On the scale D₁ = ε^(-1/128), the square of `d₁` in Section 3.3, the trace error is bounded by M
* C * ε² * ε^(59/64) for every rotation word of length at most n. -/
theorem History.exists_abs_scaledSphereWord_trace_sub_le_rpow
    {ε : ι → ℝ} (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hist : History P (fun u ↦ ε u ^ (-(1 / 128 : ℝ))) hN₀ hΛ p c ℓ M S)
    (ha : a ≤ 1) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (u : ι) (w : List (Fin 3 × Fin 3)), w.length ≤ n → ∀ y : UnitSphere,
      |scaledSphereWord (J u) w (fun x ↦
        (∑ m ∈ Finset.range (M + 1), ε u ^ (m + 2) * ((S M).slow u m).value (1, x)) -
        ε u ^ 2 * ((S 0).slow u 0).value (1, x)) y| ≤
        (M : ℝ) * C * ε u ^ 2 * ε u ^ (59 / 64 : ℝ) := by
  obtain ⟨C, hC, htrace⟩ := hist.exists_abs_scaledSphereWord_trace_sub_le ha n
  refine ⟨C, hC, ?_⟩
  intro u w hw y
  have hsmall : ε u * (ε u ^ (-(1 / 128 : ℝ))) ^ (8 : ℕ) ≤ 1 := by
    calc
      _ = ε u ^ (15 / 16 : ℝ) := by
        conv_lhs => enter [1]; rw [← Real.rpow_one (ε u)]
        rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (hε u).le, ← Real.rpow_add (hε u)]
        norm_num
      _ ≤ 1 := Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num)
  have hscale : ε u ^ (3 : ℕ) * (ε u ^ (-(1 / 128 : ℝ))) ^ (10 : ℕ) =
      ε u ^ (2 : ℕ) * ε u ^ (59 / 64 : ℝ) := by
    rw [← Real.rpow_natCast _ 10, ← Real.rpow_mul (hε u).le,
      ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 2,
      ← Real.rpow_add (hε u), ← Real.rpow_add (hε u)]
    norm_num
  exact (htrace u (ε u) (hε u).le hsmall w hw y).trans_eq (by
    rw [mul_assoc ((M : ℝ) * C), hscale, ← mul_assoc])

end

end NLW.InwardSequenceStage
