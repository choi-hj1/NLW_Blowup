module

public import NLW.Scalar.JoinError
public import NLW.Scalar.CoefficientDelay

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Delays for the smooth join error

One schedule absorbs the active-count weight for every fixed time derivative,
frequency decay order and scale decay order in the smooth-tail estimate.
-/

public section

open Filter
open scoped BigOperators SchwartzMap Topology

namespace NLW

private theorem join_error_weighted_bound {H C E F D s : ℝ} {N R k : ℕ}
    (hH : 0 < H) (hH₁ : H ≤ 1) (hC : 0 ≤ C) (hF : 0 ≤ F)
    (hs : s ≤ (k : ℝ) - (N : ℝ) / 32)
    (hest : E ≤ C * H ^ (R + k) * F) (hbudget : C * H ^ s ≤ D) :
    H ^ (-(N : ℝ) / 32) * E ≤ D * H ^ R * F := by
  calc
    _ ≤ H ^ (-(N : ℝ) / 32) * (C * H ^ (R + k) * F) :=
      mul_le_mul_of_nonneg_left hest (Real.rpow_nonneg hH.le _)
    _ = C * (H ^ (k : ℝ) * H ^ (-(N : ℝ) / 32)) * H ^ R * F := by
      rw [pow_add, Real.rpow_natCast]
      ring
    _ ≤ C * H ^ s * H ^ R * F := by
      rw [← Real.rpow_add hH, neg_div, ← sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hH hH₁ hs) hC)
          (pow_nonneg hH.le _)) hF
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbudget (pow_nonneg hH.le _)) hF

/-- The second bound in (9.31). The initial tail time can exceed any prescribed lower bound `a₀`,
and each transition start can exceed its prescribed bound `b₀`. Every monotone, divergent sequence
of transition starts satisfying the chosen delays gives the bound at its actual active count. The
constants may depend on the fixed cutoff, slope and three orders, and are uniform over all schedules
meeting the delays. -/
theorem exists_join_error_delay_bounds (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ => 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    ∃ (aₛ : ℝ) (b : ℕ → ℝ), a₀ ≤ aₛ ∧ (∀ j, b₀ j ≤ b j) ∧
      ∀ i n R : ℕ, ∃ C : ℝ, 1 ≤ C ∧
        ∀ (B : ℕ → ℝ) (hB : Tendsto B atTop atTop), Monotone B →
          (∀ j, b j ≤ B j) → ∀ a, aₛ ≤ a → ∀ x : Space,
            let N := (sourceActiveLevels B hB a).card
            let H := sourceScheduleScale h δ a
            H ^ (-(N : ℝ) / 32) * ‖iteratedDeriv i (fun t => joinError χ h δ t x) a‖ ≤
              C * H ^ R * (japaneseBracket x ^ n)⁻¹ := by
  choose C hC htail using fun i n R => exists_iteratedDeriv_joinError_le χ hχ δ i n R
  let M (N : ℕ) := ∑ i ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
    ∑ R ∈ Finset.range (N + 1), C i n (R + (N + 1))
  have hM {N i n R : ℕ} (hi : i ≤ N) (hn : n ≤ N) (hR : R ≤ N) :
      C i n (R + (N + 1)) ≤ M N := by
    exact (Finset.single_le_sum (fun r _ => hC i n (r + (N + 1)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hR))).trans
      ((Finset.single_le_sum (fun m _ => Finset.sum_nonneg (fun r _ => hC i m (r + (N + 1))))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        (Finset.single_le_sum
          (fun j _ => Finset.sum_nonneg (fun m _ =>
            Finset.sum_nonneg (fun r _ => hC j m (r + (N + 1)))))
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))
  let aLog := (2 - Real.log h⁻¹) / δ
  obtain ⟨aₛ, d, haₛ, hdelay⟩ := exists_coefficient_delay_bounds 1 M (max a₀ aLog) hh hδ
  refine ⟨aₛ, fun j => max (b₀ j) (d j), (le_max_left _ _).trans haₛ,
    fun j => le_max_left _ _, ?_⟩
  intro i n R
  let k := max i (max n R)
  refine ⟨max 1 (C i n (R + k)), le_max_left _ _, ?_⟩
  intro B hB hmono hb a ha x
  dsimp only
  let N := (sourceActiveLevels B hB a).card
  let H := sourceScheduleScale h δ a
  have hlog : 1 < Real.log H⁻¹ := by
    have ht := (div_le_iff₀ hδ).mp (((le_max_right a₀ aLog).trans haₛ).trans ha)
    rw [mul_comm a δ] at ht
    rw [log_inv_sourceScheduleScale hh]
    linarith only [ht]
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hH₁ : H ≤ 1 := by
    apply (Real.log_le_log_iff hH zero_lt_one).mp
    rw [Real.log_one]
    rw [Real.log_inv] at hlog
    linarith only [hlog]
  have hF : 0 ≤ (japaneseBracket x ^ n)⁻¹ :=
    inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos x).le _)
  by_cases hk : k ≤ N
  · let s := ((365 + N : ℕ) : ℝ) / 2 - 2 - (N : ℝ) / 32 - 180
    have hs : s ≤ ((N + 1 : ℕ) : ℝ) - (N : ℝ) / 32 := by
      dsimp only [s]
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) N]
    have hstage := hdelay B hB hmono (fun j => (le_max_right (b₀ j) (d j)).trans (hb j)) a ha
    change ((1 : ℝ) ^ (-((365 + N : ℕ) : ℝ)) + 1 ^ (4 - ((365 + N : ℕ) : ℝ))) *
      M N * H ^ s ≤ 1 at hstage
    simp only [Real.one_rpow] at hstage
    have hbudget : C i n (R + (N + 1)) * H ^ s ≤ max 1 (C i n (R + k)) := by
      apply le_trans _ (le_max_left _ _)
      have hbound := mul_le_mul_of_nonneg_right
        (hM ((le_max_left _ _).trans hk)
          (((le_max_left n R).trans (le_max_right i (max n R))).trans hk)
          (((le_max_right n R).trans (le_max_right i (max n R))).trans hk))
        (Real.rpow_nonneg hH.le s)
      rw [add_mul, one_mul] at hstage
      linarith only [hstage, hbound, mul_nonneg (hC i n (R + (N + 1)))
        (Real.rpow_nonneg hH.le s)]
    exact join_error_weighted_bound hH hH₁ (hC i n _) hF hs
      (htail i n (R + (N + 1)) h a hh hlog x) hbudget
  · have hs : (0 : ℝ) ≤ (k : ℝ) - (N : ℝ) / 32 := by
      have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt (lt_of_not_ge hk))
      linarith only [hNk, Nat.cast_nonneg (α := ℝ) N]
    exact join_error_weighted_bound hH hH₁ (hC i n _) hF hs (htail i n (R + k) h a hh hlog x)
      (by rw [Real.rpow_zero, mul_one]; exact le_max_right _ _)

end NLW
