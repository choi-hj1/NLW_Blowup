module

public import NLW.Angular.LayerMeanAtZero
public import NLW.Angular.LayerProfileRadial
public import NLW.Angular.LayerUniform
public import Mathlib.Analysis.Complex.Exponential

import NLW.Angular.LayerLinearDecay
import NLW.Angular.LayerRadialDecay
import Mathlib.Tactic.Positivity

/-! # Uniform exponential bounds for the layer inverses

The radius-zero mean inverse and the left-normalized radial primitive preserve the
inward exponential weight for indexed families of slow profiles.
-/

public section

open scoped ContDiff

namespace NLW.SlowProfile

variable {ι : Type} {a : ι → ℝ} {Γ : ι → ℝ × ℝ → ℝ}
variable {f : ∀ i, SlowProfile (a i)}

private theorem exists_common_rate_derivative_bound
    (hΓjets : ∀ k : ℕ, 1 ≤ k → ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ k (Γ i) y‖ ≤ B)
    (n : ℕ) :
    ∃ B : ℝ, ∀ k, 1 ≤ k → k ≤ n → ∀ i y, ‖iteratedFDeriv ℝ k (Γ i) y‖ ≤ B := by
  induction n with
  | zero => exact ⟨0, fun k hk hn ↦ (Nat.not_succ_le_zero 0 (hk.trans hn)).elim⟩
  | succ n ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨D, hD⟩ := hΓjets (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    refine ⟨max B D, fun k hk hn i y ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le hn with hn | rfl
    · exact (hB k hk (Nat.lt_succ_iff.mp hn) i y).trans (le_max_left _ _)
    · exact (hD i y).trans (le_max_right _ _)

/-- The radius-zero normalized mean inverse preserves the uniform exponential
weight at each joint jet order and lattice weight, with a polynomial loss.
The rate estimates are uniform in the family index at each positive order. -/
theorem LayerUniformBound.layerProfileLinearInverseAtZero
    (hf : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    {lo hi : ℝ} (hlo : 0 < lo) (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi)
    (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (ha : ∀ i, a i ≤ 0)
    (hΓjets : ∀ k : ℕ, 1 ≤ k → ∃ B : ℝ, ∀ i y, ‖iteratedFDeriv ℝ k (Γ i) y‖ ≤ B) :
    LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2))
      (fun i ↦ SlowProfile.layerProfileLinearInverseAtZero
        (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1) (ha i) (f i)) := by
  intro n j
  obtain ⟨A, hA, m, hsource⟩ := hf.uniform (fun _ _ _ ↦ (Real.exp_pos _).le) n j
  obtain ⟨B, hB⟩ := exists_common_rate_derivative_bound hΓjets n
  obtain ⟨C, hC, loss, hinv⟩ :=
    jetSeminorm_layerProfileLinearInverseAtZero_le (hi := hi) hlo n B
  refine ⟨C * A, mul_nonneg hC.le hA, m + loss, fun i x hx ↦ ?_⟩
  exact hinv (Γ i) (hΓ i) (hbox i) (fun k hk hn y ↦ hB k hk hn i y)
    (ha i) (f i) j m hA (fun k hk ↦ hsource k hk i) x hx

/-- The left-normalized radial primitive preserves the uniform exponential
weight at each joint jet order and lattice weight. Integration along a fixed
spatial fiber only uses the pointwise rate bounds. -/
theorem LayerUniformBound.layerRadialPrimitive
    (hf : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    {lo hi : ℝ} (hlo : 0 < lo) (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi) :
    LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2))
      (fun i ↦ (f i).layerRadialPrimitive) := by
  intro n j
  obtain ⟨A, hA, m, hsource⟩ := hf.uniform (fun _ _ _ ↦ (Real.exp_pos _).le) n j
  let G := max lo hi
  have hG : 0 < G := hlo.trans_le (le_max_left _ _)
  refine ⟨(2 * G + n) * A * ((2 * G) ^ m * (m.factorial : ℝ) * Real.exp (1 / (2 * G))),
    by positivity, m, fun i x hx ↦ ?_⟩
  apply (f i).jetSeminorm_layerRadialPrimitive_le_exp_poly n j m x hx
    (hlo.trans_le (hbox i x.val.2).1) ((hbox i x.val.2).2.trans (le_max_right lo hi)) hA
  intro k hk z hz hzr
  have hkn : k ≤ n := hk.elim (fun h ↦ h.le) (fun h ↦ h ▸ Nat.sub_le n 1)
  change (f i).jetSeminorm k j z ≤ A * (1 + |z.val.1|) ^ m * Real.exp (z.val.1 / Γ i x.val.2)
  rw [← hz]
  exact hsource k hkn i z hzr

end NLW.SlowProfile
