module

public import NLW.Cauchy.Sphere
public import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FunProp

/-! # Scaled cutoff profiles for angular packets -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- Place a Euclidean cutoff at a sphere center with radius scale `r`. -/
@[expose] noncomputable def packetAt (r : ℝ) (q : UnitSphere) (f : Space → ℝ) (x : Space) : ℝ :=
  f (r⁻¹ • (x - (q : Space)))

theorem contDiff_packetAt (r : ℝ) (q : UnitSphere) {f : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (packetAt r q f) :=
  hf.comp (show ContDiff ℝ ∞ (fun x : Space => r⁻¹ • (x - (q : Space))) by fun_prop)

/-- In the rescaled argument, the norm is the ambient distance divided by the radius scale. -/
theorem norm_packetAt_arg_eq_dist_div {r : ℝ} (hr : 0 < r) (q : UnitSphere) (x : Space) :
    ‖r⁻¹ • (x - (q : Space))‖ = dist x (q : Space) / r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), dist_eq_norm,
    div_eq_mul_inv, mul_comm]

/-- On the sphere, the norm of the rescaled argument is the scaled chordal distance. -/
theorem norm_packetAt_arg_eq_sphere_dist_div {r : ℝ} (hr : 0 < r) (q x : UnitSphere) :
    ‖r⁻¹ • ((x : Space) - (q : Space))‖ = dist x q / r :=
  norm_packetAt_arg_eq_dist_div hr q (x : Space)

/-- The geometric and pointwise conditions for a packet envelope, annular
transition cutoff, and core bump. -/
structure LocalPacketCutoffs (r : ℝ) (q : UnitSphere) (lam χ η : Space → ℝ) : Prop where
  smooth_lam : ContDiff ℝ ∞ lam
  smooth_chi : ContDiff ℝ ∞ χ
  smooth_eta : ContDiff ℝ ∞ η
  range : ∀ x, lam x ∈ Icc 0 1 ∧ χ x ∈ Icc 0 1 ∧ η x ∈ Icc 0 1
  vanish_outer : ∀ x, r / 10 ≤ dist x (q : Space) → lam x = 0 ∧ χ x = 0 ∧ η x = 0
  lam_one_inner : ∀ x, dist x (q : Space) ≤ r / 20 → lam x = 1
  chi_one_transition : ∀ x, 0 < lam x → lam x < 1 → χ x = 1
  eta_zero_off_core : ∀ x, lam x < 1 → η x = 0
  eta_one_inner : ∀ x, dist x (q : Space) ≤ r / 60 → η x = 1

/-- The packet cutoffs with an additional upper bound on the annular cutoff's mass. -/
structure PacketCutoffs (M : ℕ) (r : ℝ) (q : UnitSphere) (lam χ η : Space → ℝ) : Prop
    extends LocalPacketCutoffs r q lam χ η where
  thin : (M : ℝ) * (∫ x : UnitSphere, χ (x : Space) ∂sphereProb) ≤
    sphereProb.real (Metric.ball q r)

/-- Smooth Euclidean cutoffs with the prescribed radii give local packet cutoffs
after scaling and translating them to the chosen center. -/
theorem localPacketCutoffs_packetAt {r l m n p : ℝ} {lam χ η : Space → ℝ}
    (hr : 0 < r) (q : UnitSphere) (hl : 1 / 20 < l) (hlm : l < m)
    (_hmn : m < n) (hnp : n < p) (hp : p < 1 / 10)
    (hsmooth : ContDiff ℝ ∞ lam ∧ ContDiff ℝ ∞ χ ∧ ContDiff ℝ ∞ η)
    (hrange : ∀ x, lam x ∈ Icc 0 1 ∧ χ x ∈ Icc 0 1 ∧ η x ∈ Icc 0 1)
    (hlam₁ : ∀ x, ‖x‖ ≤ m → lam x = 1) (hlam₀ : ∀ x, n ≤ ‖x‖ → lam x = 0)
    (hchi₁ : ∀ x, m ≤ ‖x‖ → ‖x‖ ≤ n → χ x = 1)
    (hchi₀ : ∀ x, ‖x‖ ≤ l ∨ p ≤ ‖x‖ → χ x = 0)
    (heta₁ : ∀ x, ‖x‖ ≤ 1 / 60 → η x = 1) (heta₀ : ∀ x, 1 / 30 ≤ ‖x‖ → η x = 0) :
    LocalPacketCutoffs r q (packetAt r q lam) (packetAt r q χ) (packetAt r q η) := by
  let z := fun x : Space => r⁻¹ • (x - (q : Space))
  have hnorm (x : Space) : ‖z x‖ = dist x (q : Space) / r := norm_packetAt_arg_eq_dist_div hr q x
  have hml := hl.trans hlm
  have hnp' := hnp.trans hp
  refine ⟨contDiff_packetAt r q hsmooth.1, contDiff_packetAt r q hsmooth.2.1,
    contDiff_packetAt r q hsmooth.2.2, fun x => hrange (z x), ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hn : 1 / 10 ≤ ‖z x‖ := by
      rw [hnorm, le_div_iff₀ hr]
      linarith
    exact ⟨hlam₀ _ (hnp'.le.trans hn), hchi₀ _ (Or.inr (hp.le.trans hn)),
      heta₀ _ ((by norm_num : (1 : ℝ) / 30 ≤ 1 / 10).trans hn)⟩
  · intro x hx
    have hz : ‖z x‖ ≤ 1 / 20 := by
      rw [hnorm, div_le_iff₀ hr]
      linarith
    exact hlam₁ _ (hz.trans hml.le)
  · intro x hlampos hlamlt
    change 0 < lam (z x) at hlampos
    change lam (z x) < 1 at hlamlt
    have hm : m < ‖z x‖ := lt_of_not_ge fun hz => hlamlt.ne (hlam₁ _ hz)
    have hn : ‖z x‖ < n := lt_of_not_ge fun hz => hlampos.ne' (hlam₀ _ hz)
    exact hchi₁ _ hm.le hn.le
  · intro x hlamlt
    change lam (z x) < 1 at hlamlt
    have hm : m < ‖z x‖ := lt_of_not_ge fun hz => hlamlt.ne (hlam₁ _ hz)
    exact heta₀ _ ((by norm_num : (1 : ℝ) / 30 ≤ 1 / 20).trans (hml.le.trans hm.le))
  · intro x hx
    apply heta₁ (z x)
    rw [hnorm, div_le_iff₀ hr]
    linarith

end NLW
