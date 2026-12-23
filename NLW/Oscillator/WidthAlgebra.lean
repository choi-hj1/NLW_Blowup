module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Numerical extraction of retained gap widths

The shifted reflection bound gives an explicit prefactor for the high band.
The low-band slope and the real transfer bound give a single choice of width
constants at all retained centers.
-/

public section

namespace NLW

/-- The shift down from the strip edge by `1 / u` cancels the factor `exp (-2)`
in the lower bound for the reflected modulus. -/
theorem exp_lower_le_gap_amplitude_of_shifted_bound
    {s u k η K C h : ℝ} {B : ℂ} (hu : 0 < u) (hscale : u = k / η)
    (hlower : Real.pi * s / Real.exp 1 ^ 2 ≤ ‖B‖)
    (hupper : ‖B‖ ≤ Real.exp (2 * u * (K - 1 / u) + 4 * C) * (2 * h)) :
    (Real.pi / 2 * Real.exp (-4 * C)) * s * Real.exp (-2 * (K / η) * k) ≤ h := by
  have hexponent :
      2 * u * (K - 1 / u) + 4 * C = 2 * (K / η) * k - 2 + 4 * C := by
    calc
      2 * u * (K - 1 / u) + 4 * C = 2 * u * K - 2 + 4 * C := by
        field_simp [hu.ne']
      _ = 2 * (K / η) * k - 2 + 4 * C := by
        rw [hscale]
        ring
  let t := 2 * (K / η) * k
  have hneg : -2 * (K / η) * k = -t := by
    dsimp only [t]
    ring
  rw [hexponent] at hupper
  rw [hneg]
  apply (mul_le_mul_iff_left₀ (mul_pos (Real.exp_pos (t - 2 + 4 * C))
    (by norm_num : (0 : ℝ) < 2))).mp
  calc
    ((Real.pi / 2 * Real.exp (-4 * C)) * s * Real.exp (-t)) *
        (Real.exp (t - 2 + 4 * C) * 2) =
        Real.pi * s * (Real.exp (-4 * C) * Real.exp (-t) * Real.exp (t - 2 + 4 * C)) := by
          ring
    _ = Real.pi * s * Real.exp (-2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      rw [show -4 * C + -t + (t - 2 + 4 * C) = -2 by ring]
    _ = Real.pi * s / Real.exp 1 ^ 2 := by
      rw [show (-2 : ℝ) = -(2 * 1) by norm_num, Real.exp_neg, Real.exp_ofNat_mul, div_eq_mul_inv]
    _ ≤ h * (Real.exp (t - 2 + 4 * C) * 2) := by
      calc
        Real.pi * s / Real.exp 1 ^ 2 ≤ ‖B‖ := hlower
        _ ≤ Real.exp (t - 2 + 4 * C) * (2 * h) := hupper
        _ = _ := by ring

/-- If consecutive centers are at least `δ` apart and every radius is at most
`δ / 4`, the closed intervals are pairwise disjoint, including their endpoints. -/
theorem pairwise_disjoint_Icc_of_center_spacing {k r : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hspacing : ∀ j, δ ≤ k (j + 1) - k j)
    (hradius : ∀ j, r j ≤ δ / 4) :
    Pairwise (fun i j => Disjoint (Set.Icc (k i - r i) (k i + r i))
      (Set.Icc (k j - r j) (k j + r j))) := by
  have hmono : StrictMono k := strictMono_nat_of_lt_succ fun j => by
    linarith only [hδ, hspacing j]
  have hordered {i j : ℕ} (hij : i < j) :
      Disjoint (Set.Icc (k i - r i) (k i + r i)) (Set.Icc (k j - r j) (k j + r j)) := by
    have hcenter := hmono.monotone (Nat.succ_le_of_lt hij)
    refine Set.disjoint_left.mpr fun x hxi hxj => ?_
    exact (show k i + r i < k j - r j by
      linarith only [hδ, hspacing i, hcenter, hradius i, hradius j]).not_ge (hxj.1.trans hxi.2)
  intro i j hij
  rcases lt_or_gt_of_ne hij with hi | hj
  · exact hordered hi
  · exact (hordered hj).symm

/-- A numerical threshold for `s` can be fixed from the width multiplier and
the transfer upper constant as `1 / (24 * c₀ * Ctransfer)`, before choosing the
dilation, strip width, or centers. The lower prefactor is `c₀ * s` times the
minimum of `cLow * (2 / (3 * η))` and `π / 2 * exp (-4 * Cshift)`.
The upper constant is `c₀ * Ctransfer * s * η`. Both cutoff endpoints are included. -/
theorem exists_retained_gap_width_bounds {c₀ cLow Ctransfer Cshift : ℝ}
    (hc₀ : 0 < c₀) (hcLow : 0 < cLow) (hCtransfer : 0 < Ctransfer) :
    ∃ s₀ > (0 : ℝ), ∀ {s η K u₀ u₁ : ℝ}, 0 < s → s ≤ s₀ → 0 < η → 0 ≤ K →
      ∀ {k h : ℕ → ℝ} {B : ℕ → ℂ},
        (∀ j, 2 / 3 ≤ k j) →
        (∀ j, 2 / 3 ≤ k (j + 1) - k j) →
        (∀ j, k j / η ≤ u₀ ∨ u₁ ≤ k j / η) →
        (∀ j, h j ≤ Ctransfer * s * min (k j / η) (1 / (k j / η))) →
        (∀ j, k j / η ≤ u₀ → cLow * s * (k j / η) ≤ h j) →
        (∀ j, u₁ ≤ k j / η →
          Real.pi * s / Real.exp 1 ^ 2 ≤ ‖B j‖ ∧
          ‖B j‖ ≤ Real.exp (2 * (k j / η) * (K - 1 / (k j / η)) + 4 * Cshift) *
            (2 * h j)) →
        let w := fun j => c₀ * h j
        ∃ cₚ > (0 : ℝ), ∃ Cₚ > (0 : ℝ),
          (∀ j, 0 < w j ∧ cₚ * Real.exp (-2 * (K / η) * k j) ≤ w j ∧
            w j ≤ Cₚ / k j) ∧
          Pairwise (fun i j => Disjoint (Set.Icc (k i - 4 * w i) (k i + 4 * w i))
            (Set.Icc (k j - 4 * w j) (k j + 4 * w j))) := by
  refine ⟨1 / (24 * c₀ * Ctransfer), by positivity, ?_⟩
  intro s η K u₀ u₁ hs hsmall hη hK k h B hk hspacing hretained hupper hlow hhigh w
  let c := min (cLow * (2 / (3 * η))) (Real.pi / 2 * Real.exp (-4 * Cshift))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hkpos (j : ℕ) : 0 < k j := (by norm_num : (0 : ℝ) < 2 / 3).trans_le (hk j)
  have h_lower (j : ℕ) : c * s * Real.exp (-2 * (K / η) * k j) ≤ h j := by
    have hu : 0 < k j / η := div_pos (hkpos j) hη
    have hsExp : 0 ≤ s * Real.exp (-2 * (K / η) * k j) := by positivity
    rcases hretained j with hj | hj
    · have huMin : 2 / (3 * η) ≤ k j / η := by
        rw [← div_div]
        exact div_le_div_of_nonneg_right (hk j) hη.le
      have hexp : Real.exp (-2 * (K / η) * k j) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_nonneg hK hη.le)) (hkpos j).le
      calc
        c * s * Real.exp (-2 * (K / η) * k j) ≤
            (cLow * (2 / (3 * η))) * s * Real.exp (-2 * (K / η) * k j) := by
          rw [mul_assoc c s, mul_assoc (cLow * (2 / (3 * η))) s]
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) hsExp
        _ = cLow * s * (2 / (3 * η)) * Real.exp (-2 * (K / η) * k j) := by ring
        _ ≤ cLow * s * (2 / (3 * η)) * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ ≤ cLow * s * (k j / η) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left huMin (by positivity)
        _ ≤ h j := hlow j hj
    · obtain ⟨hB₁, hB₂⟩ := hhigh j hj
      calc
        c * s * Real.exp (-2 * (K / η) * k j) ≤
            (Real.pi / 2 * Real.exp (-4 * Cshift)) * s * Real.exp (-2 * (K / η) * k j) := by
          rw [mul_assoc c s, mul_assoc (Real.pi / 2 * Real.exp (-4 * Cshift)) s]
          exact mul_le_mul_of_nonneg_right (min_le_right _ _) hsExp
        _ ≤ h j := exp_lower_le_gap_amplitude_of_shifted_bound hu rfl hB₁ hB₂
  refine ⟨c₀ * c * s, by positivity, c₀ * Ctransfer * s * η, by positivity, ?_, ?_⟩
  · intro j
    have hlower : c₀ * c * s * Real.exp (-2 * (K / η) * k j) ≤ w j := by
      change c₀ * c * s * Real.exp (-2 * (K / η) * k j) ≤ c₀ * h j
      rw [mul_assoc c₀ c s, mul_assoc c₀]
      exact mul_le_mul_of_nonneg_left (h_lower j) hc₀.le
    refine ⟨lt_of_lt_of_le (by positivity) hlower, hlower, ?_⟩
    have hmax := (hupper j).trans
      (mul_le_mul_of_nonneg_left (min_le_right (k j / η) (1 / (k j / η))) (by positivity))
    calc
      w j ≤ c₀ * (Ctransfer * s * (1 / (k j / η))) := mul_le_mul_of_nonneg_left hmax hc₀.le
      _ = c₀ * Ctransfer * s * η / k j := by rw [one_div_div]; ring
  · apply pairwise_disjoint_Icc_of_center_spacing (by norm_num : (0 : ℝ) < 2 / 3) hspacing
    intro j
    have hmin : min (k j / η) (1 / (k j / η)) ≤ 1 := by
      by_cases hu : k j / η ≤ 1
      · exact (min_le_left _ _).trans hu
      · exact (min_le_right _ _).trans (div_le_self zero_le_one (le_of_not_ge hu))
    have hcap : h j ≤ Ctransfer * s := by
      calc
        h j ≤ Ctransfer * s * min (k j / η) (1 / (k j / η)) := hupper j
        _ ≤ Ctransfer * s * 1 := mul_le_mul_of_nonneg_left hmin (by positivity)
        _ = Ctransfer * s := mul_one _
    have hproduct := (le_div_iff₀ (show 0 < 24 * c₀ * Ctransfer by positivity)).mp hsmall
    calc
      4 * w j ≤ 4 * (c₀ * (Ctransfer * s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcap hc₀.le) (by norm_num)
      _ = (s * (24 * c₀ * Ctransfer)) * (2 / 3 / 4) := by ring
      _ ≤ 1 * (2 / 3 / 4) := mul_le_mul_of_nonneg_right hproduct (by norm_num)
      _ = 2 / 3 / 4 := one_mul _

end NLW
