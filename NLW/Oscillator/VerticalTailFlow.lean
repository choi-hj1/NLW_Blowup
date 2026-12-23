module

public import NLW.Oscillator.HolomorphicFlow
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Holomorphic extension of the oscillator tail

On the unit disk the tail equation uses the principal square root of `1 - z ^ d`.
A smaller state disk gives a quantitative time radius for the Picard construction.
-/

public section

open Filter Metric Set
open scoped NNReal Topology

namespace NLW

/-- The oscillator tail vector field with the principal square root. -/
@[expose] noncomputable def verticalTailRhs (d : ℕ) (s : ℝ) (z : ℂ) : ℂ :=
  (-2 * (s : ℂ)) * (1 - z ^ d) ^ ((2 : ℂ)⁻¹)

private theorem one_sub_pow_mem_slitPlane {d : ℕ} (hd : 0 < d) {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ^ d ∈ Complex.slitPlane := by
  have h : ‖-(z ^ d)‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz hd.ne'
  simpa only [← sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one h

private theorem sq_norm_cpow_half (w : ℂ) :
    ‖w ^ ((2 : ℂ)⁻¹)‖ ^ 2 = ‖w‖ := by
  rw [← norm_pow]
  congr 1
  exact Complex.cpow_nat_inv_pow w (n := 2) (by decide)

/-- The tail vector field is holomorphic throughout the open unit disk. -/
theorem differentiableOn_verticalTailRhs {d : ℕ} (hd : 0 < d) (s : ℝ) :
    DifferentiableOn ℂ (verticalTailRhs d s) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hz
  exact ((((hasDerivAt_pow d z).const_sub 1).cpow_const
    (c := (2 : ℂ)⁻¹) (one_sub_pow_mem_slitPlane hd hz')).const_mul
    (-2 * (s : ℂ))).differentiableAt.differentiableWithinAt

/-- The speed is bounded by three times the scaling parameter on the closed unit disk. -/
theorem norm_verticalTailRhs_le (d : ℕ) {s : ℝ} (hs : 0 ≤ s) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖verticalTailRhs d s z‖ ≤ 3 * s := by
  have hw : ‖(1 : ℂ) - z ^ d‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖z ^ d‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_pow]
        linarith [pow_le_one₀ (norm_nonneg z) hz (n := d)]
  have hsqrt : ‖((1 : ℂ) - z ^ d) ^ ((2 : ℂ)⁻¹)‖ ≤ 3 / 2 := by
    have hsquare := (sq_norm_cpow_half (1 - z ^ d)).trans_le hw
    nlinarith [norm_nonneg (((1 : ℂ) - z ^ d) ^ ((2 : ℂ)⁻¹))]
  rw [verticalTailRhs, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg hs]
  calc
    _ ≤ 2 * s * (3 / 2) := mul_le_mul_of_nonneg_left hsqrt (mul_nonneg (by norm_num) hs)
    _ = 3 * s := by ring

/-- At inverse-degree scaling the derivative is the indicated quotient by the
principal square root. -/
theorem hasDerivAt_verticalTailRhs {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : s = (d : ℝ)⁻¹) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (verticalTailRhs d s) (z ^ (d - 1) / (1 - z ^ d) ^ ((2 : ℂ)⁻¹)) z := by
  have h := (((hasDerivAt_pow d z).const_sub 1).cpow_const
    (c := (2 : ℂ)⁻¹) (one_sub_pow_mem_slitPlane hd hz)).const_mul (-2 * (s : ℂ))
  unfold verticalTailRhs
  convert h using 1
  symm
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [show (2 : ℂ)⁻¹ - 1 = -((2 : ℂ)⁻¹) by norm_num, Complex.cpow_neg,
    hs, Complex.ofReal_inv, Complex.ofReal_natCast]
  calc
    _ = ((d : ℂ)⁻¹ * (d : ℂ)) * (z ^ (d - 1) / (1 - z ^ d) ^ ((2 : ℂ)⁻¹)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hd', one_mul]

/-- On a disk with `r ^ d ≤ 1 / 2`, the tail vector field has Lipschitz constant
`2 * r ^ (d - 1)` at inverse-degree scaling. -/
theorem lipschitzOnWith_verticalTailRhs {d : ℕ} (hd : 0 < d) {s r : ℝ}
    (hs : s = (d : ℝ)⁻¹) (hr : 0 ≤ r) (hr₁ : r < 1) (hrd : r ^ d ≤ 1 / 2) :
    LipschitzOnWith (⟨2 * r ^ (d - 1), mul_nonneg (by norm_num) (pow_nonneg hr _)⟩ : ℝ≥0)
      (verticalTailRhs d s) (closedBall 0 r) := by
  have hmem : ∀ z ∈ closedBall (0 : ℂ) r, ‖z‖ ≤ r := fun z hz => by
    simpa only [mem_closedBall, dist_zero_right] using hz
  apply (convex_closedBall (0 : ℂ) r).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun z hz => (hasDerivAt_verticalTailRhs hd hs ((hmem z hz).trans_lt hr₁)).hasDerivWithinAt)
  intro z hz
  have hzpow : ‖z ^ d‖ ≤ 1 / 2 := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg z) (hmem z hz) _).trans hrd
  have hlower : 1 / 2 ≤ ‖(1 : ℂ) - z ^ d‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z ^ d)
    rw [norm_one] at htri
    linarith only [htri, hzpow]
  have hsqrt : 1 / 2 ≤ ‖((1 : ℂ) - z ^ d) ^ ((2 : ℂ)⁻¹)‖ := by
    have hsq := hlower.trans_eq (sq_norm_cpow_half (1 - z ^ d)).symm
    nlinarith [norm_nonneg (((1 : ℂ) - z ^ d) ^ ((2 : ℂ)⁻¹))]
  change ‖z ^ (d - 1) / (1 - z ^ d) ^ ((2 : ℂ)⁻¹)‖ ≤ 2 * r ^ (d - 1)
  rw [norm_div, norm_pow]
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hsqrt)).mpr
  calc
    ‖z‖ ^ (d - 1) ≤ r ^ (d - 1) := pow_le_pow_left₀ (norm_nonneg z) (hmem z hz) _
    _ ≤ (2 * r ^ (d - 1)) * ‖((1 : ℂ) - z ^ d) ^ ((2 : ℂ)⁻¹)‖ := by
      have h := mul_le_mul_of_nonneg_left hsqrt (pow_nonneg hr (d - 1))
      linarith only [h]

/-- The tail initial value determines a holomorphic solution on the open time disk
with a continuous extension to its boundary. The displacement estimate holds on
the closed time disk, where the solution also stays in the prescribed state disk. -/
theorem exists_vertical_tail_flow {d : ℕ} (hd : 0 < d) {s r H : ℝ} {z₀ : ℂ}
    (hs : s = (d : ℝ)⁻¹) (hH : 0 < H) (hr₁ : r < 1) (hrd : r ^ d ≤ 1 / 2)
    (hroom : ‖z₀‖ + 4 * s * H ≤ r) (hsmall : H * r ^ (d - 1) < 1 / 2) :
    ∃ R : ℂ → ℂ, ContinuousOn R (closedBall 0 H) ∧ R 0 = z₀ ∧
      (∀ t ∈ ball 0 H, HasDerivAt R (verticalTailRhs d s (R t)) t) ∧
      MapsTo R (closedBall 0 H) (closedBall 0 r) ∧
      ∀ t ∈ closedBall 0 H, ‖R t - R 0‖ ≤ 3 * s * ‖t‖ ∧ ‖R t - R 0‖ ≤ 3 * s * H := by
  have hspos : 0 < s := hs ▸ inv_pos.mpr (Nat.cast_pos.mpr hd)
  have hsH : 0 < s * H := mul_pos hspos hH
  have hr : 0 ≤ r := by linarith only [hroom, norm_nonneg z₀, hsH]
  have hstate : closedBall z₀ (4 * s * H) ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_add_norm_sub' z z₀).trans ((add_le_add le_rfl hz).trans hroom)
  have hunit : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr₁
  let M : ℝ≥0 := ⟨3 * s, mul_nonneg (by norm_num) hspos.le⟩
  obtain ⟨R, hRc, hR₀, hR', hdisp⟩ := exists_holomorphic_flow (z₀ := z₀) (M := M)
    hH ((differentiableOn_verticalTailRhs hd s).mono (hstate.trans hunit))
    (fun z hz => norm_verticalTailRhs_le d hspos.le (by
      have hz' := hunit (hstate hz)
      rw [mem_ball, dist_zero_right] at hz'
      exact hz'.le))
    ((lipschitzOnWith_verticalTailRhs hd hs hr hr₁ hrd).mono hstate)
    (by change H * (3 * s) < 4 * s * H; nlinarith only [hsH])
    (by change H * (2 * r ^ (d - 1)) < 1; linarith only [hsmall])
  have hbound (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) H) : ‖R t - z₀‖ ≤ 3 * s * H := by
    have ht' : ‖t‖ ≤ H := by simpa only [mem_closedBall, dist_zero_right] using ht
    exact (hdisp t ht).trans (mul_le_mul_of_nonneg_left ht' M.coe_nonneg)
  refine ⟨R, hRc, hR₀, hR', fun t ht => hstate ?_, fun t ht => ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    exact (hbound t ht).trans (by nlinarith only [hsH])
  · rw [hR₀]
    exact ⟨hdisp t ht, hbound t ht⟩

/-- A holomorphic tail solution through an interior state agrees near zero with
any other local solution through the same state. -/
theorem vertical_tail_flow_eventuallyEq {d : ℕ} (hd : 0 < d) {s r H : ℝ}
    {z₀ : ℂ} {R₁ R₂ : ℂ → ℂ} (hs : s = (d : ℝ)⁻¹) (hH : 0 < H)
    (hz₀ : ‖z₀‖ < r) (hr₁ : r < 1) (hrd : r ^ d ≤ 1 / 2)
    (hsmall : H * r ^ (d - 1) < 1 / 2) (h₁₀ : R₁ 0 = z₀) (h₂₀ : R₂ 0 = z₀)
    (h₁ : ∀ t ∈ ball 0 H, HasDerivAt R₁ (verticalTailRhs d s (R₁ t)) t)
    (h₂ : ∀ t ∈ ball 0 H, HasDerivAt R₂ (verticalTailRhs d s (R₂ t)) t) :
    R₁ =ᶠ[𝓝 0] R₂ := by
  have hstate : closedBall z₀ (r - ‖z₀‖) ⊆ closedBall (0 : ℂ) r := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    exact (norm_le_norm_add_norm_sub' z z₀).trans (by linarith only [hz])
  exact holomorphic_flow_eventuallyEq hH (sub_pos.mpr hz₀)
    ((lipschitzOnWith_verticalTailRhs hd hs ((norm_nonneg z₀).trans hz₀.le) hr₁ hrd).mono hstate)
    (by change H * (2 * r ^ (d - 1)) < 1; linarith only [hsmall])
    h₁₀ h₂₀ h₁ h₂

end NLW
